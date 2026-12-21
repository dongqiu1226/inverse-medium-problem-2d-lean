import NextB3Polar

/-! Turn ordinary Cartesian bounds on the uncut optical coefficients
into transport bounds on the actual smoothed beam. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Plane Medium)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo (basis_expand grad)
open Helmholtz.Concentration.BTwo.Ge (NearC axis_second)
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1800000

namespace Shell
variable {S T : Set Plane} {A : ℝ} {f : ScalarField} {Y : Velocity}
  {x : Plane} {n : ℕ}

theorem Rect.shrink (h : Rect S n A f) (hs : T ⊆ S) : Rect T n A f := by
  induction n generalizing f with
  | zero => exact fun _ hx => h.val (hs hx)
  | succ n ih => exact ⟨fun x hx => h.1 x (hs hx),fun i => ih (h.next i)⟩

theorem coord_le (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,coord_norm]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg (x 1))
  · exact le_add_of_nonneg_left (sq_nonneg (x 0))

theorem plane_le (h : ∀ i : Fin 2, |x i| ≤ A) : ‖x‖ ≤ A+A := by
  have hA := (abs_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [coord_norm]
  have hh (i : Fin 2) : x i ^ 2 ≤ A^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  nlinarith [hh 0,hh 1]

theorem Rect.frechet (h : Rect S (n+1) A f) (hA : 0 ≤ A) (hx : x ∈ S) :
    ‖fderiv ℝ f x‖ ≤ A+A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hh (i : Fin 2) : ‖v i • fderiv ℝ f x (basisVec i)‖ ≤ ‖v‖*A := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (coord_le v _) ((h.next i).val hx) (norm_nonneg _) (norm_nonneg _)
  calc
    _ = ‖v 0 • fderiv ℝ f x (basisVec 0) + v 1 • fderiv ℝ f x (basisVec 1)‖ := by
      rw [← map_smul,← map_smul,← map_add,basis_expand]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (hh 0) (hh 1)).trans_eq (by ring))

theorem Rect.laplacian (h : Rect S 3 A f) (ho : IsOpen S)
    (hc : ∀ x ∈ S, LocalC f x) : Rect S 1 (A+A) (laplace f) := by
  apply (((h.next 0).next 0).plus ho ((h.next 1).next 1)).congr ho
  intro z hz
  exact (congrArg₂ (· + ·) (axis_second (hc z hz).second (basisVec 0) (basisVec 0))
    (axis_second (hc z hz).second (basisVec 1) (basisVec 1))).trans (laplace_two f z).symm

theorem Rect.gradient (h : Rect S (n+1) A f) : Coords S n A (grad f) := by
  intro i
  fin_cases i
  · exact h.next 0
  exact h.next 1

theorem vector_jet (h : Coords S 1 A Y) (hA : 0 ≤ A) (hx : x ∈ S) :
    ContDiffAt ℝ 1 Y x ∧ ‖Y x‖ ≤ A+A ∧ ‖fderiv ℝ Y x‖ ≤ (A+A)+(A+A) := by
  have h₁ (i : Fin 2) : ContDiffAt ℝ 1 (fun z => Y z i • basisVec i) x :=
    ((h i).smooth hx).smul contDiffAt_const
  have he : Y = (fun z => Y z 0 • basisVec 0) + (fun z => Y z 1 • basisVec 1) :=
    funext fun y => (basis_expand (Y y)).symm
  have hc : ContDiffAt ℝ 1 Y x := by
    rw [he]
    exact (h₁ 0).add (h₁ 1)
  refine ⟨hc,plane_le (fun i => (h i).val hx),?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [add_mul]
  apply plane_le
  intro i
  let P : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := P.hasFDerivAt.comp x (hc.differentiableAt one_ne_zero).hasFDerivAt
  have h' : ‖fderiv ℝ (P ∘ Y) x‖ ≤ A+A := (h i).frechet hA hx
  have hv := ((fderiv ℝ (P ∘ Y) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h' (norm_nonneg v))
  rw [hd.fderiv] at hv
  exact hv
end Shell

namespace Cone
open Shell
variable {n : Medium} {y z : Plane} {r Z R A : ℝ}

/-- Uniformity still to be obtained at the level of the inverse ray map
and the density. These are bounds on the raw, real optical functions. -/
structure RawBounds (p : Source n y r R) (Z A : ℝ) : Prop where
  phase : Rect (field y r Z) 4 A p.timeField
  lead : Rect (field y r Z) 3 A p.lead
  correct : Rect (field y r Z) 1 A p.correct

namespace RawBounds
variable {p : Source n y r R} (h : RawBounds p Z A) (g : Crop y Z R)
include h

theorem cut :
    Rect (field y r Z) 4 A (p.beam g).φ ∧ Rect (field y r Z) 3 A (p.beam g).a ∧
      Rect (field y r Z) 1 A (p.beam g).b := by
  have ho := field_open y r Z
  exact ⟨h.phase.congr ho (fun x hx => (p.beam_agrees g hx).1.symm),
    h.lead.congr ho (fun x hx => (p.beam_agrees g hx).2.1.symm),
    h.correct.congr ho (fun x hx => (p.beam_agrees g hx).2.2.symm)⟩

theorem point (hA : 0 ≤ A) (hz : z ∈ field y r Z) :
    JetPoint (p.beam g) n y p.X p.T r (4*A) z := by
  obtain ⟨hφ,ha,hb⟩ := h.cut g
  obtain ⟨hc,hY,hd⟩ := vector_jet hφ.down.down.gradient hA hz
  have h₁ := hφ.down.laplacian (field_open _ _ _) fun _ hx => (p.extension g hx.1).1
  have h₂ := ha.laplacian (field_open _ _ _) fun _ hx => (p.extension g hx.1).2
  have hA' : A+A ≤ 4*A := by linarith
  have hA'' : (A+A)+(A+A) ≤ 4*A := by linarith
  exact ⟨p.chart g hz,hc,hY.trans hA',hd.trans hA'',(hb.val hz).trans (by linarith),
    (hb.frechet hA hz).trans hA',(h₁.val hz).trans hA',
    ⟨h₁.diff hz,(h₁.frechet (by linarith) hz).trans hA''⟩,
    ⟨h₂.diff hz,(h₂.frechet (by linarith) hz).trans hA''⟩⟩
end RawBounds
end Cone
#print axioms Shell.vector_jet
#print axioms Cone.RawBounds.point
end Helmholtz.Simple.Upper.Defect
end
