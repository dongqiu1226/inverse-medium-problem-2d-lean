import FinishADiskRead

/-! Matrix elements of both the spectral and time terms.
The first factor lives in the incident angular space for the
density, and in the physical plane for the evolution. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProduct Real
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Pair Represents)
open Helmholtz.P1S4Sandwich (comb)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance realForms (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F

def form (A : H →L[ℂ] H) : H →L[ℝ] H →L[ℝ] ℂ := by
  let L : H →ₗ[ℝ] H →L[ℝ] ℂ :=
    { toFun := fun u => ((innerSL ℂ u).comp A).restrictScalars ℝ
      map_add' := by
        intro u v
        ext w : 1
        exact inner_add_left _ _ _
      map_smul' := by
        intro r u
        ext w : 1
        change inner ℂ (r • u) (A w) = r • inner ℂ u (A w)
        rw [← algebraMap_smul ℂ r u]
        exact inner_smul_real_left (𝕜:=ℂ) u (A w) r }
  refine L.mkContinuous ‖A‖ ?_
  intro u
  change ‖((innerSL ℂ u).comp A).restrictScalars ℝ‖ ≤ _
  rw [norm_restrictScalars,mul_comm]
  exact (opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])

theorem form_norm (A : H →L[ℂ] H) : ‖form A‖ ≤ ‖A‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) ?_
  intro u
  change ‖((innerSL ℂ u).comp A).restrictScalars ℝ‖ ≤ _
  rw [norm_restrictScalars,mul_comm]
  exact (opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])

def matrix (V : H →L[ℂ] State) (A : H →L[ℂ] H) (p : Pair) :=
  inner ℂ (evaluation V p.1) (A (evaluation V p.2))

variable {V : H →L[ℂ] State} {L h : ℝ} {j : ℕ}

theorem Budget.smooth (hv : Budget V j h L) (A : H →L[ℂ] H) :
    ContDiff ℝ ∞ (matrix V A) :=
  (hv.1.comp contDiff_fst).inner ℂ ((A.restrictScalars ℝ).contDiff.comp
    (hv.1.comp contDiff_snd))

theorem Budget.action (hv : Budget V j h L) (A : H →L[ℂ] H) :
    Represents (V ∘L A ∘L V†) (matrix V A) := by
  intro f _
  filter_upwards [hv.2.1 (A ((V†) f))] with x hx
  have he : (fun y => inner ℂ (V ((A†) (evaluation V x)) y) (f y)) =ᵐ[volume]
      (fun y => matrix V A (x,y) * f y) := by
    filter_upwards [hv.2.1 ((A†) (evaluation V x))] with y hy
    rw [hy,RCLike.inner_apply,inner_conj_symm,adjoint_inner_left,mul_comm]
    rfl
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (V ((A†) (evaluation V x))) f).congr he,?_⟩
  change V (A ((V†) f)) x = _
  rw [hx,← adjoint_inner_left A,adjoint_inner_right V,L2.inner_def]
  exact integral_congr_ae he

theorem projection_bound (u : Plane → H) (hu : ContDiff ℝ ∞ u)
    {P : Pair →L[ℝ] Plane} (hp : ‖P‖ ≤ 1) (i : ℕ) (x : Pair) :
    ‖iteratedFDeriv ℝ i (u ∘ P) x‖ ≤ ‖iteratedFDeriv ℝ i u (P x)‖ := by
  rw [P.iteratedFDeriv_comp_right hu x (show (i:WithTop ℕ∞) ≤ ∞ by
    exact_mod_cast (le_top : (i:ℕ∞) ≤ ⊤))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using (pow_le_one₀ (norm_nonneg _) hp : ‖P‖^i ≤ 1)

theorem Budget.bound (hv : Budget V j h L) (hh : 0 < h) (hL : 0 < L)
    (A : H →L[ℂ] H) (p : Pair) :
    ‖iteratedFDeriv ℝ j (matrix V A) p‖ ≤ ‖A‖ * (comb j * (L*L*(h^(j+2))⁻¹)) := by
  have hf := hv.1.comp (fst ℝ Plane Plane).contDiff
  have hg := hv.1.comp (snd ℝ Plane Plane).contDiff
  refine ((form A).norm_iteratedFDeriv_le_of_bilinear hf hg p (n:=j)
    (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).trans ?_
  apply mul_le_mul (form_norm A) _ (by positivity) (norm_nonneg _)
  rw [comb,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact P1S4Embed.product_bound hh hL hi' (norm_nonneg _)
    ((projection_bound _ hv.1 (norm_fst_le ℝ Plane Plane) i p).trans (hv.2.2 i hi' _))
    ((projection_bound _ hv.1 (norm_snd_le ℝ Plane Plane) (j-i) p).trans
      (hv.2.2 (j-i) (Nat.sub_le _ _) _))

#print axioms Budget.action
#print axioms Budget.bound
end Helmholtz.Main.Evaluation
end
