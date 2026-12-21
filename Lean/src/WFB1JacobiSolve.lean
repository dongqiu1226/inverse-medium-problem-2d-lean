import WFB1Volterra

/-!
Class C, Lemmas 5.2 and 5.5, source/main.tex 1478–1514 and 1640–1659.
Invert the Volterra equation on the whole space of continuous paths.
The coefficient F is the curvature along the normalized ray times d².
All regularity statements here concern dependence on F, not time.
-/
noncomputable section
namespace Helmholtz.WFB1.Jacobi
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

def clock : Path := ⟨fun t ↦ t.val, continuous_subtype_val⟩

theorem clock_bound : ‖clock‖ ≤ 1 := by
  apply (clock.norm_le zero_le_one).mpr
  intro t
  change ‖(t : ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg t.property.1]
  exact t.property.2

def system (F : Path) : Op := 1 + weighted F
def solve (F : Path) : Path := Ring.inverse (system F) clock

variable {F Y : Path}

private theorem perturbed_identity {R : Type} [NormedRing R] [CompleteSpace R]
    (B : R) (h : ‖B‖ < 1) : IsUnit (1 + B) := by
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one
    (show ‖-B‖ < 1 by rw [norm_neg]; exact h)

theorem system_unit (h : ‖F‖ < 1) : IsUnit (system F) := by
  exact perturbed_identity (weighted F) ((weighted_bound F).trans_lt h)

theorem solve_system (h : IsUnit (system F)) : system F (solve F) = clock := by
  change (system F * Ring.inverse (system F)) clock = clock
  rw [Ring.mul_inverse_cancel _ h]
  rfl

theorem solve_unique (h : IsUnit (system F)) (hy : system F Y = clock) : Y = solve F := by
  unfold solve
  rw [← hy]
  change Y = (Ring.inverse (system F) * system F) Y
  rw [Ring.inverse_mul_cancel _ h]
  rfl

theorem solve_eq (h : IsUnit (system F)) : solve F = clock - weighted F (solve F) :=
  eq_sub_iff_add_eq.mpr (solve_system h)

theorem solve_integral (h : IsUnit (system F)) (t : I) :
    solve F t = (t : ℝ) - ∫ s : I, kern t s * (F s * solve F s) := by
  exact congrArg (fun Y : Path ↦ Y t) (solve_eq h)

theorem integral_unique (h : IsUnit (system F))
    (hy : ∀ t : I, Y t = (t : ℝ) - ∫ s : I, kern t s * (F s * Y s)) :
    Y = solve F := by
  apply solve_unique h
  ext t
  exact eq_sub_iff_add_eq.mp (hy t)

private theorem smooth_inverse_apply {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (T : E →L[ℝ] G →L[ℝ] G) (u : G) (x : E)
    (h : IsUnit (1 + T x)) {m : WithTop ENat} :
    ContDiffAt ℝ m (fun a ↦ Ring.inverse (1 + T a) u) x := by
  have hs : ContDiffAt ℝ m (fun a ↦ 1 + T a) x :=
    contDiffAt_const.add T.contDiff.contDiffAt
  have hi : ContDiffAt ℝ m Ring.inverse (1 + T x) := contDiffAt_ringInverse ℝ h.unit
  exact (hi.comp x hs).clm_apply contDiffAt_const

theorem solve_regular (h : IsUnit (system F)) {m : WithTop ENat} : ContDiffAt ℝ m solve F :=
  smooth_inverse_apply (E:=Path) (G:=Path) weighted clock F h

theorem solve_bound (h : ‖F‖ ≤ 1/4) : ‖solve F‖ ≤ 2 := by
  have hb := ((weighted F).le_opNorm (solve F)).trans
    (mul_le_mul_of_nonneg_right ((weighted_bound F).trans h) (norm_nonneg _))
  have he : ‖solve F‖ ≤ ‖clock‖ + ‖weighted F (solve F)‖ :=
    (congrArg norm (solve_eq (system_unit (h.trans_lt (by norm_num))))).le.trans (norm_sub_le _ _)
  linarith [clock_bound]

theorem solve_error (h : ‖F‖ ≤ 1/4) : ‖solve F - clock‖ ≤ 2 * ‖F‖ := by
  have he : solve F - clock = - weighted F (solve F) := by
    rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg]
    exact solve_eq (system_unit (h.trans_lt (by norm_num)))
  rw [he, norm_neg, mul_comm]
  exact ((weighted F).le_opNorm _).trans
    (mul_le_mul (weighted_bound F) (solve_bound h) (norm_nonneg _) (norm_nonneg _))

theorem solve_endpoint (h : ‖F‖ ≤ 1/4) : 1/2 ≤ solve F 1 := by
  have he := ((solve F - clock).norm_coe_le_norm 1).trans (solve_error h)
  change ‖solve F 1 - (1:ℝ)‖ ≤ 2 * ‖F‖ at he
  rw [Real.norm_eq_abs] at he
  linarith [(abs_le.mp he).1]

#print axioms clock_bound
#print axioms system_unit
#print axioms solve_system
#print axioms solve_unique
#print axioms solve_eq
#print axioms solve_integral
#print axioms integral_unique
#print axioms solve_regular
#print axioms solve_bound
#print axioms solve_error
#print axioms solve_endpoint
end Helmholtz.WFB1.Jacobi
end
