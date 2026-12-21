import FinishCrossAnnulusIntegral
import FinishADiskFamily

/-! §4.8 (C). A bound for mixed matrix elements with different
endpoint Hilbert spaces. The same argument treats both the truncated
angular synthesis map and the localized band propagator. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late.LongJets
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology InnerProduct
open Helmholtz.Data (Plane)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (plateau plateau_compact)
open Helmholtz.Interfaces (Pair State)
open Helmholtz.P1S4Actual (Pure fixedRow near)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Main.Evaluation (Budget evaluation projection_bound)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 2000000

structure Cap (j : ℕ) (A : ℝ) (f : Pair → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : 0 ≤ A
  jets : ∀ i ≤ j, ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ A

variable {j : ℕ} {A C h X Y : ℝ} {f g : Pair → ℂ} {l : Plane → ℝ} {b : Symbol}

theorem Cap.scale (hf : Cap j A f) {c : ℂ} (hc : ‖c‖ ≤ C) :
    Cap j (C*A) (fun x => c * f x) := by
  have hC := (norm_nonneg _).trans hc
  have hA := hf.bound
  refine ⟨contDiff_const.mul hf.smooth,by positivity,?_⟩
  intro i hi p
  change ‖iteratedFDeriv ℝ i (c • f) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp hf.smooth i).contDiffAt,norm_smul]
  exact mul_le_mul hc (hf.jets i hi p) (norm_nonneg _) hC

theorem Cap.mul (hf : Cap j A f) (hg : Cap j C g) :
    Cap j (2^j*(A*C)) (fun p => f p*g p) := by
  have hA := hf.bound
  have hC := hg.bound
  refine ⟨hf.smooth.mul hg.smooth,by positivity,?_⟩
  intro i hi p
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth p (n:=i)
    (by exact_mod_cast (le_top : (i:ℕ∞) ≤ ⊤))).trans ?_
  calc
    _ ≤ ∑ r ∈ Finset.range (i+1), (i.choose r:ℝ)*(A*C) := by
      apply Finset.sum_le_sum
      intro r hr
      have hs := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hf.jets r (hs.trans hi) p) (by positivity))
        (hg.jets (i-r) ((Nat.sub_le _ _).trans hi) p) (norm_nonneg _) (by positivity)).trans_eq
          (mul_assoc _ _ _)
    _ = (2:ℝ)^i*(A*C) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

def maskInput (l : Plane → ℝ) (p : Pair) : ℂ := l p.2

theorem mask_cap (hl : plateau l (21/16) (23/16)) (j : ℕ) :
    ∃ A : ℝ, 0 < A ∧ Cap j A (maskInput l) := by
  let v := fun x => (l x:ℂ)
  have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp hl.1
  have hk : HasCompactSupport v := (plateau_compact hl).comp_left Complex.ofReal_zero
  have h (i : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ p, ‖iteratedFDeriv ℝ i (maskInput l) p‖ ≤ A := by
    have hd : Continuous (iteratedFDeriv ℝ i v) := hv.continuous_iteratedFDeriv (by
      exact_mod_cast (le_top : (i:ℕ∞) ≤ ⊤))
    obtain ⟨z,hz⟩ := hd.norm.exists_forall_ge_of_hasCompactSupport (hk.iteratedFDeriv i).norm
    refine ⟨1+‖iteratedFDeriv ℝ i v z‖,by positivity,?_⟩
    intro p
    exact (projection_bound v hv (norm_snd_le ℝ Plane Plane) i p).trans
      ((hz p.2).trans (le_add_of_nonneg_left zero_le_one))
  induction j with
  | zero =>
    obtain ⟨A,hA,ha⟩ := h 0
    refine ⟨A,hA,hv.comp contDiff_snd,hA.le,?_⟩
    intro i hi
    have he : i = 0 := by omega
    subst i
    exact ha
  | succ j ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨C,hC,hc⟩ := h (j+1)
    refine ⟨A+C,by positivity,ha.smooth,by positivity,?_⟩
    intro i hi p
    rcases hi.eq_or_lt with rfl|hi
    · exact (hc p).trans (le_add_of_nonneg_left hA.le)
    exact (ha.jets _ (Nat.le_of_lt_succ hi) p).trans (le_add_of_nonneg_right hC.le)

theorem output_budget (hb : Pure b) (j : ℕ) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i ≤ j, ∀ x,
      ‖iteratedFDeriv ℝ i (fixedRow b h) x‖ ≤ X*(h^(i+1))⁻¹ := by
  obtain ⟨R,_,hr⟩ := hb.compact.isCompact.isBounded.exists_pos_norm_le
  have hn : near b 0 R := fun z hz => by rw [dist_zero_right]; exact hr z hz
  obtain ⟨X,hX,hs⟩ := P1S4Embed.realizations hb.cutoff
    (Eventually.of_forall hn.localize) j
  refine ⟨X,hX,?_⟩
  filter_upwards [hs,self_mem_nhdsWithin] with h hu hh
  obtain ⟨u,hu,hd⟩ := hu
  have ht := hb.realizes hh
  have he := (Main.Evaluation.unique ht.smooth.continuous ht.acts).symm.trans
    (Main.Evaluation.unique hu.smooth.continuous hu.acts)
  rw [he]
  exact hd

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance realMixed (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F

private def mixedForm (V : H →L[ℂ] State) : State →L[ℝ] H →L[ℝ] ℂ := by
  let L : State →ₗ[ℝ] H →L[ℝ] ℂ :=
    { toFun := fun u => ((innerSL ℂ u).comp V).restrictScalars ℝ
      map_add' := by
        intro u v
        ext w : 1
        exact inner_add_left (𝕜 := ℂ) u v (V w)
      map_smul' := by
        intro r u
        ext w : 1
        change inner ℂ (r • u) (V w) = r • inner ℂ u (V w)
        rw [← algebraMap_smul ℂ r u]
        exact inner_smul_real_left (𝕜:=ℂ) u (V w) r }
  refine L.mkContinuous ‖V‖ ?_
  intro u
  change ‖((innerSL ℂ u).comp V).restrictScalars ℝ‖ ≤ _
  rw [norm_restrictScalars,mul_comm]
  exact (opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])

private theorem mixed_norm (V : H →L[ℂ] State) : ‖mixedForm V‖ ≤ ‖V‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) ?_
  intro u
  change ‖((innerSL ℂ u).comp V).restrictScalars ℝ‖ ≤ _
  rw [norm_restrictScalars,mul_comm]
  exact (opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])

def mixed (b : Symbol) (h : ℝ) (V Z : H →L[ℂ] State) (p : Pair) :=
  inner ℂ (fixedRow b h p.1) (V (evaluation Z p.2))

theorem mixed_cap {V Z : H →L[ℂ] State} (hh : 0 < h) (hu : h ≤ 1)
    (hb : Pure b) (hX : 0 < X) (hY : 0 < Y)
    (hx : ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (fixedRow b h) x‖ ≤ X*(h^(i+1))⁻¹)
    (hz : Budget Z j h Y) (hv : ‖V‖ ≤ C) :
    Cap j (C*(2^j*(X*Y*(h^(j+2))⁻¹))) (mixed b h V Z) := by
  have hC := (norm_nonneg _).trans hv
  have hd := (hb.realizes hh).smooth
  have hf := hd.comp (fst ℝ Plane Plane).contDiff
  have hg := hz.1.comp (snd ℝ Plane Plane).contDiff
  refine ⟨hf.inner ℂ ((V.restrictScalars ℝ).contDiff.comp hg),by positivity,?_⟩
  intro i hi p
  refine ((mixedForm V).norm_iteratedFDeriv_le_of_bilinear hf hg p (n:=i)
    (by exact_mod_cast (le_top : (i:ℕ∞) ≤ ⊤))).trans ?_
  apply mul_le_mul ((mixed_norm V).trans hv) _ (by positivity) hC
  calc
    _ ≤ ∑ r ∈ Finset.range (i+1), (i.choose r:ℝ)*(X*Y*(h^(i+2))⁻¹) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr' := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      exact P1S4Embed.product_bound hh hX hr' (norm_nonneg _)
        ((projection_bound _ hd (norm_fst_le ℝ Plane Plane) r p).trans (hx r (hr'.trans hi) _))
        ((projection_bound _ hz.1 (norm_snd_le ℝ Plane Plane) (i-r) p).trans
          (hz.2.2 (i-r) ((Nat.sub_le _ _).trans hi) _))
    _ = (2:ℝ)^i*(X*Y*(h^(i+2))⁻¹) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) hi)
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_of_le_one hh.le hu (by omega))) (by positivity)) (by positivity) (by positivity)

#print axioms Cap.scale
#print axioms Cap.mul
#print axioms mask_cap
#print axioms output_budget
#print axioms mixed_cap
end Helmholtz.Nontrapping.ShellGain.Late.LongJets
end
