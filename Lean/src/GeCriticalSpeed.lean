import GeCriticalDirections

/-!
Lemma 5.6, lines 1761–1764. Classification C.
The derivative of a unit entry velocity is transverse. The
derivative of the boundary tangent has the same curvature term
for the two observations.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Critical
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Rigidity Helmholtz.Paper.WKB
open scoped Topology ContDiff Real

variable {F : Optics} {b R s : ℝ} {n : Index} {V : Directions} {q : PairX} {x : Plane}

def angleRate (V : Directions) (x : Plane) (s : ℝ) :=
  inner ℝ (deriv (V x) s) (quarter (V x s))

theorem Heading.side (h : Heading F b R n V) (hx : x ∈ ball (0:Plane) R) (s : ℝ) :
    deriv (V x) s = angleRate V x s • quarter (V x s) := by
  obtain ⟨_,_,hv,hi⟩ := h.2 x hx
  have hd := (hv s).hasDerivAt
  have hf (t : ℝ) : inner ℝ (V x t) (V x t) = 1 := by
    rw [real_inner_self_eq_norm_sq,(hi t).1.1,one_pow]
  have hh := pair_derivative hd hd
  rw [show (fun t ↦ inner ℝ (V x t) (V x t)) = fun _ ↦ (1:ℝ) from funext hf] at hh
  have he := hh.unique (hasDerivAt_const s (1:ℝ))
  rw [real_inner_comm (V x s)] at he
  have hz : inner ℝ (V x s) (deriv (V x) s) = 0 := by linarith
  have hu : 1*‖V x s‖^2 = 1 := by rw [(hi s).1.1,one_pow,one_mul]
  simpa only [one_mul] using! orthogonal_formula hu hz

theorem Heading.second (h : Heading F b R n V)
    (hr : 1 < R) (hb : R < b) (hx : x ∈ ball (0:Plane) R) (s : ℝ) :
    HasDerivAt (deriv (F.travel x))
      (angleRate V x s * F.cosine x s - b⁻¹ * F.cosine x s) s := by
  have hd := pair_derivative (((h.2 x hx).2.2.1 s).hasDerivAt)
    (tangent_derivative (zero_lt_one.trans (hr.trans hb)) s)
  have he : deriv (F.travel x) = fun t ↦ -inner ℝ (V x t) (arcTangent b t) :=
    funext fun t ↦ (h.time hr hb hx t).deriv
  rw [he]
  convert hd.neg using 1 <;> try rfl
  rw [h.side hx s,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (arcTangent b s),transverse,(h.cosine hr hb hx s).1]
  unfold normalPart
  ring

#print axioms Heading.side
#print axioms Heading.second
end Helmholtz.Paper.Stationary.Critical
end
