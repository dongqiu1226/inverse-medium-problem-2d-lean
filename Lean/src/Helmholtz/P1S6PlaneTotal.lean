import Helmholtz.P1S6PlaneTest
import Helmholtz.P1S6WeakResolvent

/-! Lemma 6.2, lines 2310–2332. Class C. Every exact total plane wave at the fixed background solves the homogeneous equation and obeys a common polynomial bound, even for varying directions. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable (M : Model ℂ) {h : ℝ} {B : ℂ → ℂ} {F : LocalOp}

def total (F : LocalOp) (h : ℝ) (θ : Angle) :=
  beam h⁻¹ θ + R M F (baseOp area coordinates M (beam h⁻¹ θ))

theorem total_weak (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : 0 < h) (ht' : h ≤ 1) (hg : GPSDirect h F)
    (hj : Normalized B) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates h B)) (θ : Angle) :
    Weak insertTest (freeDifferential h) (baseOp area coordinates M) (total M F h θ) 0 := by
  have hw := background_weak M bg hb ht ht' hg hu hf (baseOp area coordinates M (beam h⁻¹ θ))
  intro f
  rw [total,inner_add_right,hw f,differential,inner_sub_left,beam_weak ht hj hu hf,
    ← adjoint_inner_right,self_base,inner_zero_right,sub_add_cancel]

theorem total_bound (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    {t : ℕ → ℝ} {P : ℕ → LocalOp} (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1)
    (hg : ∀ i, GPSDirect (t i) (P i)) (θ : ℕ → Angle) :
    Moderate t (fun i => total M (P i) (t i) (θ i)) := by
  let D := Real.sqrt (area.real univ)
  let V := baseOp area coordinates M
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨1, D + 93*‖V‖*D, by positivity,Eventually.of_forall fun i => ?_⟩
  let u := beam (t i)⁻¹ (θ i)
  have he : ‖u‖ = D := by rw [show D = _ from congrArg Real.sqrt (beam_energy (t i)⁻¹ (θ i)).symm,
      Real.sqrt_sq (norm_nonneg _)]
  have hv := V.le_opNorm u
  rw [he] at hv
  have hp := ht i
  have hr := (background_eq M bg hb hp (ht' i) (hg i)).2
  have hx := ((R M (P i)).le_opNorm (V u)).trans (mul_le_mul hr hv (norm_nonneg _) (by positivity))
  have hy : D ≤ D * (t i)⁻¹ := le_mul_of_one_le_right hd (one_le_inv₀ hp |>.mpr (ht' i))
  refine (norm_add_le u (R M (P i) (V u))).trans ?_
  rw [he,pow_one]
  exact (add_le_add hy hx).trans_eq (by ring)


#print axioms total
#print axioms total_weak
#print axioms total_bound
end Cone
end Helmholtz.Instability.P1HS

