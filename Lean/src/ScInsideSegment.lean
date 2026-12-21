import ScNoReturn

/-!
Lemma 4.8, line 1204. A ray with both endpoints inside the
closed ball cannot leave the ball between them. The proof
uses only flatness off the ball and uniqueness for the reference
medium at the actual energy.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


variable {m : Fn} {X P : ℝ → Plane} {R : ℝ}

theorem local_flat_derivative (hf : flatOutside m R)
    {x : Plane} (hx : R < ‖x‖) : fderiv ℝ m x = 0 := by
  have he : m =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (Ioi_mem_nhds hx)] with y hy
    exact hf y hy
  rw [he.fderiv_eq]
  simp

theorem tangent_exterior (hf : flatOutside m R)
    {x p : Plane} (hx : R < ‖x‖) (ht : inner ℝ x p = 0) :
    solves m (fun t ↦ x + (2*t) • p) (fun _ ↦ p) ∧
      ∀ t : ℝ, ‖x‖ ≤ ‖x + (2*t) • p‖ := by
  have hsize (t : ℝ) : ‖x‖ ≤ ‖x + (2*t) • p‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,real_inner_smul_right,ht]
    nlinarith only [sq_nonneg ‖(2*t) • p‖]
  refine ⟨?_,hsize⟩
  intro u
  have hu := hx.trans_le (hsize u)
  constructor
  · rw [hf _ hu,div_one]
    simpa only [mul_one] using
      (((hasDerivAt_id' u).const_mul (2:ℝ)).smul_const p).const_add x
  · refine ⟨0,hasDerivAt_const u p,?_⟩
    intro w
    simp [local_flat_derivative hf hu]

/-- At an interior maximum of the radius, the tangent free line is
a global solution and is therefore the entire orbit. -/
theorem maximum_outside (hu : AllUnique m) (hf : flatOutside m R)
    (ho : solves m X P) {u : ℝ} (he : R < ‖X u‖)
    (hmax : IsLocalMax (fun s ↦ ‖X s‖) u) : ∀ t : ℝ, R < ‖X t‖ := by
  have hm : IsLocalMax (fun s ↦ inner ℝ (X u) (X s)) u := by
    filter_upwards [hmax] with s hs
    change inner ℝ (X u) (X s) ≤ inner ℝ (X u) (X u)
    rw [real_inner_self_eq_norm_sq,sq]
    exact (real_inner_le_norm (X u) (X s)).trans
      (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  have hd : HasDerivAt (fun s ↦ inner ℝ (X u) (X s))
      (inner ℝ (X u) ((2/m (X u)) • P u)) u :=
    (innerSL ℝ (X u)).hasFDerivAt.comp_hasDerivAt u (ho u).1
  have htan := hm.hasDerivAt_eq_zero hd
  rw [hf _ he,div_one,real_inner_smul_right] at htan
  obtain ⟨hl,hsize⟩ := tangent_exterior hf he
    ((mul_eq_zero.mp htan).resolve_left (by norm_num))
  intro t
  have ha := (hu _ _ _ _ (shift_solution ho u) hl (by simp) (by simp) (t-u)).1
  change X (u + (t-u)) = _ at ha
  rw [show u + (t-u) = t by ring] at ha
  rw [ha]
  exact he.trans_le (hsize _)

theorem inside_segment (hu : AllUnique m) (hf : flatOutside m R)
    (ho : solves m X P) {a b : ℝ} (ha : ‖X a‖ ≤ R) (hb : ‖X b‖ ≤ R) :
    ∀ t ∈ Icc a b, ‖X t‖ ≤ R := by
  intro t ht
  let F := fun t ↦ ‖X t‖
  have hc : Continuous F :=
    (continuous_iff_continuousAt.mpr (fun s ↦ (ho s).1.continuousAt)).norm
  obtain ⟨u,hu',hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (show (Icc a b).Nonempty from ⟨t,ht⟩) hc.continuousOn
  by_contra! h
  have he : R < ‖X u‖ := h.trans_le (hmax ht)
  have hau : a < u := lt_of_le_of_ne hu'.1 (by
    intro heq
    rw [← heq] at he
    exact he.not_ge ha)
  have hub : u < b := lt_of_le_of_ne hu'.2 (by
    intro heq
    rw [heq] at he
    exact he.not_ge hb)
  have hm : IsLocalMax F u := hmax.isLocalMax (Icc_mem_nhds hau hub)
  exact (maximum_outside hu hf ho he hm a).not_ge ha

#print axioms local_flat_derivative
#print axioms tangent_exterior
#print axioms maximum_outside
#print axioms inside_segment

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
