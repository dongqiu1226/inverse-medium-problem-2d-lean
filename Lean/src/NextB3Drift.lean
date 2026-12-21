import NextB3Annular

/-! Estimate the reciprocal speed and the divergence of the normalized
field from Cartesian derivatives of the phase. The positive lower bound
comes from the last straight exterior leg. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo (basis_expand eval_two inner_basis grad_eval)
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1700000

variable {S : Set Plane} {Y : Velocity} {n : ℕ} {p : Beam}
  {A B c L U V : ℝ} {x z : Plane} {a : ScalarField}

theorem coords_diff (h : Coords S (n+1) A Y) (hz : z ∈ S) : DifferentiableAt ℝ Y z := by
  have h₁ (i : Fin 2) : DifferentiableAt ℝ (fun x => Y x i • basisVec i) z :=
    ((h i).diff hz).smul (differentiableAt_const _)
  have he : Y = (fun x => Y x 0 • basisVec 0) + (fun x => Y x 1 • basisVec 1) :=
    funext fun y => (basis_expand (Y y)).symm
  exact he.symm ▸ (h₁ 0).add (h₁ 1)

theorem diverge_eq (h : DifferentiableAt ℝ Y z) :
    divergence Y z = part 0 (fun x => Y x 0) z + part 1 (fun x => Y x 1) z := by
  have hh (i : Fin 2) : part i (fun x => Y x i) z = fderiv ℝ Y z (basisVec i) i := by
    let P : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    change fderiv ℝ (P ∘ Y) z (basisVec i) = _
    rw [(P.hasFDerivAt.comp z h.hasFDerivAt).fderiv]
    rfl
  rw [divergence,Fin.sum_univ_two,inner_basis,inner_basis,hh,hh]

theorem divergence_rect (h : Coords S (n+1) A Y) (ho : IsOpen S) :
    Rect S n (A+A) (divergence Y) := by
  apply (((h 0).next 0).plus ho ((h 1).next 1)).congr ho
  exact fun z hz => (diverge_eq (coords_diff h hz)).symm

theorem drift_rect (ho : IsOpen S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : Coords S 3 A Y) (ha : Rect S 3 B a) :
    Rect S 2 (combination B A 3) (drift Y a) := by
  have hv : Coords S 3 ((2:ℝ)^3*B*A) (normalizedField Y a) := by
    intro i
    simpa only [normalizedField,PiLp.smul_apply,smul_eq_mul,Pi.mul_def] using
      ha.times ho hB hA (h i)
  exact (divergence_rect hv ho).complex ho

def margin (L U : ℝ) := 2*(1-L^2/U^2)

theorem margin_positive (hL : 0 ≤ L) (hU : L < U) : 0 < margin L U := by
  have hu := hL.trans_lt hU
  apply mul_pos (by norm_num)
  rw [sub_pos,div_lt_iff₀ (by positivity),one_mul]
  nlinarith

theorem speed_margin (hr : OuterRay p z L) (hx : ‖x‖ ≤ L)
    (hz : z ∈ annulus U V) (hU : L < U) :
    margin L U ≤ transport p.Y (totalPhase p x) z := by
  have he : z ≠ x := by
    intro he
    have hh := hz.1
    rw [he] at hh
    linarith
  have hh := (outer_positive ((norm_nonneg _).trans hx) hU hz.1.le hx hr.unit hr.straight).2
  have hp : totalPhase p x = p.φ + radialDist x := rfl
  rw [transport,hp,fderiv_add hr.regular.diff (radius_smooth he).diff,
    ContinuousLinearMap.add_apply,← grad_eval,← grad_eval,← hr.gradient,radial_vector he,
    ← inner_add_left,real_inner_comm]
  exact hh

structure Base (p : Beam) (L U V B : ℝ) : Prop where
  phase : Rect (annulus U V) 4 B p.φ
  lead : Rect (annulus U V) 3 B p.a
  legs : ∀ z ∈ annulus U V, OuterRay p z L

theorem Base.velocity (h : Base p L U V B) : Coords (annulus U V) 3 B p.Y := by
  intro i
  apply (h.phase.next i).congr (annulus_open _ _)
  intro z hz
  dsimp only
  rw [(h.legs _ hz).gradient]
  fin_cases i <;> simp [part,dirOne,Helmholtz.Concentration.BTwo.grad]

theorem Base.principal (h : Base p L U V B) (hB : 0 ≤ B) :
    jetBound p.Y (annulus U V) 3 (flowCost B 3 B) (asComplex p.a) :=
  along (annulus_open _ _) hB hB h.velocity (h.lead.complex (annulus_open _ _))

theorem normalized_bounds (hL : 0 ≤ L) (hU : L < U) (V : ℝ) (hB : 0 ≤ B) :
    ∃ A, 0 ≤ A ∧ ∀ p : Beam, Base p L U V B → ∀ x : Plane, ‖x‖ ≤ L →
      jetBound p.Y (annulus U V) 2 A (asComplex (invSpeed p x)) ∧
      jetBound p.Y (annulus U V) 2 A (drift p.Y (invSpeed p x)) := by
  obtain ⟨J,hJ,hf⟩ := radial_rect hU V
  let A₀ := combination B (B+J) 3
  let A₁ := invCost A₀ (margin L U) 3
  let A₂ := combination A₁ B 3
  have h₀ := combine_nonneg hB (add_nonneg hB hJ.le) 3
  have h₁ : 0 ≤ A₁ := inv_cost_nn A₀ (margin_positive hL hU) 3
  have h₂ : 0 ≤ A₂ := combine_nonneg h₁ hB 3
  refine ⟨max (flowCost B 2 A₁) (flowCost B 2 A₂),
    (flow_cost_nn h₁ B 2).trans (le_max_left _ _),?_⟩
  intro p hp x hx
  have ho := annulus_open U V
  have hy := hp.velocity
  have hv : Coords (annulus U V) 2 B p.Y := fun i => (hy i).down
  have hh : Rect (annulus U V) 4 (B+J) (totalPhase p x) := hp.phase.plus ho (hf x hx)
  have ht := rect_real_flow ho hB (add_nonneg hB hJ.le) hy hh
  have hr : Rect (annulus U V) 3 A₁ (invSpeed p x) :=
    ht.reciprocal ho h₀ (margin_positive hL hU)
      (fun z hz => speed_margin (hp.legs z hz) hx hz hU)
  exact ⟨(along ho hB h₁ hv (hr.down.complex ho)).increase (le_max_left _ _),
    (along ho hB h₂ hv (drift_rect ho hB h₁ hy hr)).increase (le_max_right _ _)⟩

#print axioms Base.principal
#print axioms normalized_bounds
end Helmholtz.Simple.Upper.Defect.Shell
end
