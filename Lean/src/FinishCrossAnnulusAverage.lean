import FinishCrossAnnulusSpectral
import FinishCrossAnnulusShort

/-! §4.8 (C). The spectral integral and the cyclic time integral.
Each differentiation order uses only finitely many bounds on the
rows. The powers below need only be polynomial. They are independent
of the medium path, the weights, the patch and the accuracy order. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late.LongJets
open Set Filter MeasureTheory Causal
open scoped Topology ContDiff Real InnerProduct
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Pair State Smoothing)
open Helmholtz.P1S4Actual (Pure restricted twist)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Main.Evaluation (Homogeneous Interior)
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Physics observed)
open Helmholtz.P1S4Profile (Profile)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 2800000

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ h : ℝ} {B : Symbol}

def Price (j : ℕ) (C h : ℝ) (f : Helmholtz.Interfaces.Pair → ℂ) :=
  ContDiff ℝ j f ∧ ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C*(h^(2*j+12))⁻¹

private theorem spectral_price (q : Homogeneous) (P : Physics Y G D S k₀ A d) (hs : 5 ≤ S)
    (H : TimeGap.Band χ «ω» a b T) (M : MediumAt G U m d) (O : MediumAt G U n d)
    (hb : Pure B) (hl : plateau l (21/16) (23/16)) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (w : Weights (m h)) (z : Weights (n h)),
      Price j C h (Function.uncurry (spectralKernel D S a b h χ l B w z)) := by
  obtain ⟨X,hX,hx⟩ := density_jets q P hs H M hb hl (j+2)
  obtain ⟨Z,hZ,hz⟩ := density_jets q P hs H O hb hl (j+2)
  let K := Icc (a^2) (b^2)
  have hK : 0 ≤ volume.real K := ENNReal.toReal_nonneg
  let C := 2^(j+2)*(X*Z)*volume.real K
  refine ⟨C+1,by unfold C; positivity,?_⟩
  filter_upwards [hx,hz,M.admitted,O.admitted,Early.Leg.continuous P H M O hb hb,small_schur]
    with h h₁ h₂ hm hn hc hg w z
  have hp := hg.1
  let U := observedPair D S h B B w z
  let V := spectralRows D l (m h) (n h) h
  let F (E : ℝ) (p : Helmholtz.Interfaces.Pair) := (h:ℂ)^2 *
    (oneDensity D S h χ l B w E p * oneDensity D S h χ l B z E p)
  have hU : Continuous (bandProfile χ U) := hc w z
  have hV : Continuous (bandProfile χ V) :=
    (input_profile hp hm.1.1.continuous hn.1.1.continuous hl.1.continuous
      (plateau_compact hl) (positive_rows P.classical P.lower P.radius P.cuts hm.2 hm.1)
      (positive_rows P.classical P.lower P.radius P.cuts hn.2 hn.1)
      H.profile (fun _ _ => 1)).1
  have he (p : Helmholtz.Interfaces.Pair) (E : ℝ) : F E p =
      (h:ℂ)^2 * ((χ E:ℂ)^2*densityPair h (U.1 E p.1) (V.1 E p.2) *
        densityPair h (U.2 E p.1) (V.2 E p.2)) := by
    simp only [F,oneDensity,U,V,observedPair,spectralRows,inputRows,maskPair]
    ring
  have hcont (p : Helmholtz.Interfaces.Pair) : ContinuousOn (fun E => F E p) K := by
    have eq : (fun E => F E p) = fun E => (gramScale h:ℂ)⁻¹ *
        inner ℂ (bandProfile χ U (p.1,E)) (bandProfile χ V (p.2,E)) := by
      funext E
      rw [he,profile_inner hp,inv_mul_cancel_left₀
        (Complex.ofReal_ne_zero.mpr (scale_pos hp).ne')]
    rw [eq]
    exact (continuous_const.mul ((hU.comp (continuous_const.prodMk continuous_id)).inner
      (𝕜:=ℂ) (hV.comp (continuous_const.prodMk continuous_id)))).continuousOn
  have heq : Function.uncurry (spectralKernel D S a b h χ l B w z) = average K F := by
    funext p
    change productKernel a b h χ U V p.1 p.2 = _
    rw [productKernel,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun E => (he p E).symm)
  have hsm : ‖(h:ℂ)^2‖ ≤ 1 := by
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact pow_le_one₀ hp.le hg.2.1
  have hd (E : ℝ) (hE : E ∈ K) : Cap (j+2)
      (1*(2^(j+2)*((X*(h^(j+2+4))⁻¹)*(Z*(h^(j+2+4))⁻¹)))) (F E) :=
    ((h₁ w E hE).mul (h₂ z E hE)).scale hsm
  rw [heq]
  have hi := integral_bound (show IsCompact K from isCompact_Icc) (B:=1*(2^(j+2)*((X*(h^(j+2+4))⁻¹)*(Z*(h^(j+2+4))⁻¹)))) (by positivity) hcont
    (fun E hE => (hd E hE).smooth) j (fun i hi E hE => (hd E hE).jets i hi)
  refine ⟨hi.1,fun p => (hi.2 p).trans ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  unfold C
  rw [show 2*j+12 = (j+2+4)+(j+2+4) by omega,pow_add h (j+2+4)]
  exact le_of_eq (by ring)

private theorem short_price (e : Interior) (hm : Smoothing m) (hn : Smoothing n)
    (H : Profile χ) (hb : Pure B) (hl : plateau l (21/16) (23/16))
    (ha : ContDiff ℝ 1 α) (ht : ∀ t, α t ≠ 0 → |t| ≤ T) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      Price j C h (Function.uncurry (Early.restrictedKernel m n B χ α l h)) := by
  obtain ⟨X,hX,hx⟩ := short_jets e hm H hb hl (j+2)
  obtain ⟨Z,hZ,hz⟩ := short_jets e hn H hb hl (j+2)
  have hc := (cyclic_cont ha).continuous
  obtain ⟨t,hL⟩ := hc.norm.exists_forall_ge_of_hasCompactSupport (cyclic_compact ht).norm
  let R := |T/(2*π)|+1
  let L := ‖cyclic α t‖+1
  have hr : 0 < R := by unfold R; positivity
  have hl' : 0 < L := by unfold L; positivity
  let C := L*(2^(j+2)*(X*Z))*(2*R)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hx,hz,small_schur] with h h₁ h₂ hg
  have hp := hg.1
  let K := Icc (-(R/h)) (R/h)
  let F (s : ℝ) (p : Helmholtz.Interfaces.Pair) := ((h⁻¹^2:ℝ):ℂ) * (cyclic α (h*s) *
      (shortRow m B χ l h s p * shortRow n B χ l h (-s) p))
  have heq : Function.uncurry (Early.restrictedKernel m n B χ α l h) = average K F := by
    funext p
    change ((h⁻¹^2:ℝ):ℂ) * (∫ s, cyclic α (h*s) *
      (shortRow m B χ l h s p * shortRow n B χ l h (-s) p)) = ∫ s in K, F s p
    rw [← integral_const_mul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro s hs
    have hz' : cyclic α (h*s) = 0 := by
      by_contra hv
      apply hs
      have ht' := cyclic_bound ht (h*s) hv
      rw [abs_mul,abs_of_pos hp,mul_comm] at ht'
      exact abs_le.mp ((le_div_iff₀ hp).mpr (ht'.trans ((le_abs_self _).trans
        (le_add_of_nonneg_right zero_le_one))))
    simp [F,hz']
  have hcont (p : Helmholtz.Interfaces.Pair) : ContinuousOn (fun s => F s p) K :=
    (continuous_const.mul ((hc.comp (continuous_const.mul continuous_id)).mul
      ((h₁.1 p).mul ((h₂.1 p).comp continuous_id.neg)))).continuousOn
  have hscale : ‖((h⁻¹^2:ℝ):ℂ)‖ ≤ (h^2)⁻¹ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ h⁻¹^2),inv_pow]
  have hd (s : ℝ) : Cap (j+2)
      ((h^2)⁻¹*(L*(2^(j+2)*((X*(h^(j+2+2))⁻¹)*(Z*(h^(j+2+2))⁻¹))))) (F s) :=
    (((h₁.2 s).mul (h₂.2 (-s))).scale
      ((hL (h*s)).trans (le_add_of_nonneg_right zero_le_one))).scale hscale
  rw [heq]
  have hi := integral_bound (show IsCompact K from isCompact_Icc)
    (B:=(h^2)⁻¹*(L*(2^(j+2)*((X*(h^(j+2+2))⁻¹)*(Z*(h^(j+2+2))⁻¹))))) (by positivity) hcont
    (fun s _ => (hd s).smooth) j (fun i hi s _ => (hd s).jets i hi)
  have hv : volume.real K = 2*R/h := by
    rw [show K = Icc (-(R/h)) (R/h) from rfl,Real.volume_real_Icc_of_le
      (neg_le_self (by positivity))]
    ring
  refine ⟨hi.1,fun p => (hi.2 p).trans ?_⟩
  rw [hv]
  calc
    _ = C*(h^(2*j+11))⁻¹ := by
      unfold C
      rw [show 2*j+11 = (j+2+2)+(j+2+2)+3 by omega,pow_add h (j+2+2+(j+2+2)) 3,
        pow_add h (j+2+2) (j+2+2)]
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_of_le_one hp.le hg.2.1 (by omega))) (by unfold C; positivity)

theorem exact_price (e : Interior) (q : Homogeneous)
    (P : Physics Y G D S k₀ A d) (hs : 5 ≤ S) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (O : MediumAt G U n d)
    (hb : Pure B) (hl : plateau l (21/16) (23/16)) (ha : ContDiff ℝ 1 α) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (w : Weights (m h)) (z : Weights (n h)),
      Price j C h (Function.uncurry (exactLongK D S a b m n B χ «ω» α l h w z)) := by
  obtain ⟨X,hX,hx⟩ := spectral_price q P hs H M O hb hl j
  obtain ⟨Z,hZ,hz⟩ := short_price e M.motion.smooth O.motion.smooth H.profile hb hl
    (Early.weights_short H ha) (Early.short_support H α) j
  refine ⟨X+Z,by positivity,?_⟩
  filter_upwards [hx,hz] with h hu hv w z
  have hd := hu w z
  refine ⟨hd.1.sub hv.1,?_⟩
  intro p
  change ‖iteratedFDeriv ℝ j (Function.uncurry (spectralKernel D S a b h χ l B w z) -
    Function.uncurry (Early.restrictedKernel m n B χ (shortWeight «ω» α) l h)) p‖ ≤ _
  rw [iteratedFDeriv_sub hd.1 hv.1,Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hd.2 p) (hv.2 p))

#print axioms exact_price
end Helmholtz.Nontrapping.ShellGain.Late.LongJets
end
