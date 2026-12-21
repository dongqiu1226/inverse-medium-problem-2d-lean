import NextB3Rect

/-! Pass from Cartesian jets to repeated differentiation along the
velocity field. Inverse derivatives are obtained from f · f⁻¹ = 1,
on the region separated from zero. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo (basis_expand eval_two inner_basis)
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1600000

variable {S : Set Plane} {Y : Velocity} {n : ℕ} {A B c : ℝ} {x : Plane}
  {a : ScalarField} {f : Amplitude}

def Coords (S : Set Plane) (n : ℕ) (A : ℝ) (Y : Velocity) :=
  ∀ i : Fin 2, Rect S n A (fun z => Y z i)

def combination (A B : ℝ) (n : ℕ) := 2^n*A*B + 2^n*A*B

theorem combine_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    0 ≤ combination A B n := by unfold combination; positivity

theorem rect_flow (ho : IsOpen S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : Coords S n A Y) (hf : Rect S (n+1) B f) :
    Rect S n (combination A B n) (alongY Y f) := by
  have hi (i : Fin 2) := ((hy i).complex ho).times ho hA hB (hf.next i)
  apply ((hi 0).plus ho (hi 1)).congr ho
  intro z hz
  exact (eval_two (fderiv ℝ f z) (Y z)).symm

theorem rect_real_flow (ho : IsOpen S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : Coords S n A Y) (hf : Rect S (n+1) B a) :
    Rect S n (combination A B n) (transport Y a) := by
  have hi (i : Fin 2) := (hy i).times ho hA hB (hf.next i)
  apply ((hi 0).plus ho (hi 1)).congr ho
  intro z hz
  simpa only [Pi.add_apply,Pi.mul_apply,part,dirOne,map_add,map_smul,smul_eq_mul,transport]
    using congrArg (fderiv ℝ a z) (basis_expand (Y z))

def flowCost (A : ℝ) : ℕ → ℝ → ℝ
  | 0,B => B
  | n+1,B => max B (flowCost A n (combination A B n))

theorem flow_cost_nn (hB : 0 ≤ B) (A : ℝ) (n : ℕ) : 0 ≤ flowCost A n B := by
  cases n with
  | zero => exact hB
  | succ n => exact hB.trans (le_max_left _ _)

theorem along (ho : IsOpen S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : Coords S n A Y) (hf : Rect S n B f) :
    jetBound Y S n (flowCost A n B) f := by
  induction n generalizing f B with
  | zero => exact fun _ hx => hf.val hx
  | succ n ih =>
    have hh : Coords S n A Y := fun i => (hy i).down
    exact ⟨fun z hz => ⟨(hf.val hz).trans (le_max_left _ _),hf.smooth hz⟩,
      (ih (combine_nonneg hA hB n) hh (rect_flow ho hA hB hh hf)).increase (le_max_right _ _)⟩

def invCost (A c : ℝ) : ℕ → ℝ
  | 0 => c⁻¹
  | n+1 => max c⁻¹ ((2:ℝ)^n * ((2:ℝ)^n * invCost A c n * invCost A c n) * A)

theorem inv_cost_nn (A : ℝ) (hc : 0 < c) (n : ℕ) : 0 ≤ invCost A c n := by
  cases n with
  | zero => exact (inv_pos.mpr hc).le
  | succ n => exact (inv_pos.mpr hc).le.trans (le_max_left _ _)

theorem inverse_partial (ha : DifferentiableAt ℝ a x) (hz : a x ≠ 0) (i : Fin 2) :
    part i (fun z => (a z)⁻¹) x = -((a x)⁻¹ * (a x)⁻¹ * part i a x) := by
  let g := fun z => (a z)⁻¹
  have h₁ := Rect.product_rule ha (show DifferentiableAt ℝ g x from ha.inv hz) i
  have hh : a*g =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [ha.continuousAt.eventually_ne hz] with z he
    exact mul_inv_cancel₀ he
  have h₂ : part i (a*g) x = 0 := by
    rw [part,dirOne,hh.fderiv_eq]
    simp
  rw [h₂] at h₁
  change part i g x = _
  change 0 = a x * part i g x + part i a x * (a x)⁻¹ at h₁
  apply mul_left_cancel₀ hz
  calc
    a x * part i g x = -(part i a x * (a x)⁻¹) := by linarith
    _ = _ := by field_simp <;> ring

theorem Rect.reciprocal (ha : Rect S n A a) (ho : IsOpen S)
    (hA : 0 ≤ A) (hc : 0 < c) (he : ∀ z ∈ S, c ≤ a z) :
    Rect S n (invCost A c n) (fun z => (a z)⁻¹) := by
  have hv (z : Plane) (hz : z ∈ S) : ‖(a z)⁻¹‖ ≤ c⁻¹ := by
    rw [Real.norm_eq_abs,abs_inv,abs_of_pos (hc.trans_le (he z hz))]
    simpa only [one_div] using one_div_le_one_div_of_le hc (he z hz)
  induction n with
  | zero => exact hv
  | succ n ih =>
    refine ⟨fun z hz => ⟨(hv z hz).trans (le_max_left _ _),
      (ha.smooth hz).inv (hc.trans_le (he z hz)).ne'⟩,?_⟩
    intro i
    have hi := ih ha.down
    have hn := inv_cost_nn A hc n
    have hh := ((hi.times ho hn hn hi).times ho (by positivity) hA (ha.next i)).neg ho
    apply (hh.enlarge (le_max_right _ _)).congr ho
    intro z hz
    exact (inverse_partial (ha.diff hz) (hc.trans_le (he z hz)).ne' i).symm

#print axioms along
#print axioms Rect.reciprocal
end Helmholtz.Simple.Upper.Defect.Shell
end
