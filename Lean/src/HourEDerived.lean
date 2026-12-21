import HourEGradient
import HourEVariation

/-! Recover the W¹,¹ endpoint estimate from the two first-order
multipliers in the differentiated Santaló formula. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Interfaces.RayForms (actualFlow actualExit)
open MeasureTheory Set Filter
open scoped Real
set_option maxHeartbeats 2200000

variable {s : Survey} {A L C R : ℝ} {w : Phase} {x : Plane} {a : Medium}

def rayE (s : Survey) (a : Medium) (q : EndsE) (t : ℝ) := (actualFlow s.b a q t).1

structure RieszRowsE (s : Survey) (a : Medium) (C : ℝ) where
  kernel : ℝ → Plane → Fin 2 → ℝ
  coeff : EndsE → ℝ → Fin 2 → PartE → ℝ
  rays : ∀ᵐ q ∂incomingMeasure s.b, ChordE (rayE s a q) (actualExit s.b a q) C
  size : ∀ R : ℝ, 1 ≤ R → ∀ z j, |kernel R z j| ≤ C*rieszMajorE R z
  bound : ∀ᵐ q ∂incomingMeasure s.b, ∀ t ∈ Ioc 0 (actualExit s.b a q), ∀ j l,
    |coeff q t j l| ≤ C

variable {e : EndpointE s A} {r : RieszRowsE s a C}

def jetPairE (w : Phase) (z : EndsE) (f : PartE → ℝ) :=
  f .value*w z.1 z.2 + f .left*tangent w z.1 z.2 + f .right*second w z.1 z.2

theorem jetPairE_bound (hc : 0 ≤ C) (w : Phase) (z : EndsE) (f : PartE → ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    |jetPairE w z f| ≤ 2*C*massJetE w z.1 z.2 := by
  have ht : |tangent w z.1 z.2| ≤ gradSize w z.1 z.2 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hu : |second w z.1 z.2| ≤ gradSize w z.1 z.2 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  unfold jetPairE massJetE
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  simp only [abs_mul]
  linarith only [mul_le_mul_of_nonneg_right (hf .value) (abs_nonneg (w z.1 z.2)),
    mul_le_mul (hf .left) ht (abs_nonneg _) hc,mul_le_mul (hf .right) hu (abs_nonneg _) hc,
    mul_nonneg hc (abs_nonneg (w z.1 z.2))]

def RieszRowsE.row (r : RieszRowsE s a C) (e : EndpointE s A) (w : Phase)
    (R : ℝ) (x : Plane) (q : EndsE) (t : ℝ) :=
  ∑ j : Fin 2, r.kernel R (x-rayE s a q t) j * jetPairE w (e.pt q) (r.coeff q t j)

def RieszRowsE.output (r : RieszRowsE s a C) (e : EndpointE s A) (w : Phase)
    (R : ℝ) (x : Plane) :=
  ∫ q, (∫ t in Ioc 0 (actualExit s.b a q), r.row e w R x q t) ∂incomingMeasure s.b

def rowCostDerivativeE (C : ℝ) := 4*C^2*(2*C*π)

theorem RieszRowsE.integrated (r : RieszRowsE s a C) (e : EndpointE s A) (hc : 0 < C)
    (hr : 1 ≤ R) (x : Plane) (w : Phase) :
    ∀ᵐ q ∂incomingMeasure s.b,
      |∫ t in Ioc 0 (actualExit s.b a q), r.row e w R x q t| ≤
        (rowCostDerivativeE C*R)*massJetE w (e.pt q).1 (e.pt q).2 := by
  filter_upwards [r.rays,r.bound] with q hq hb
  let M := massJetE w (e.pt q).1 (e.pt q).2
  have hm : 0 ≤ M := massJetE_pos _ _ _
  have hp := zero_lt_one.trans_le hr
  refine (hq.row (x:=x) hc hp (show 0 ≤ 4*C^2*M by positivity) ?_).trans_eq ?_
  · intro t ht
    let z := x-rayE s a q t
    have h (j : Fin 2) :
        |r.kernel R z j * jetPairE w (e.pt q) (r.coeff q t j)| ≤
          C*rieszMajorE R z*(2*C*M) := by
      rw [abs_mul]
      exact mul_le_mul (r.size R hr z j) (jetPairE_bound hc.le w _ _ (hb t ht j))
        (abs_nonneg _) (by unfold rieszMajorE; positivity)
    rw [row,Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans_eq ?_)
    unfold z
    ring
  · unfold rowCostDerivativeE M
    ring

def gradientCostE (s : Survey) (A C : ℝ) := rowCostDerivativeE C*A^2*(period s.b+1)

theorem RieszRowsE.estimate (r : RieszRowsE s a C) (e : EndpointE s A) (hc : 0 < C)
    (hr : 1 ≤ R) (x : Plane) (hw : firstRegular w) :
    ‖r.output e w R x‖ ≤ gradientCostE s A C*
      (R*(twoNorm (period s.b) w + gradientOne (period s.b) w)) := by
  obtain ⟨hi,he⟩ := e.massJet hw
  have hp := zero_lt_one.trans_le hr
  refine (norm_integral_le_of_norm_le (hi.const_mul (rowCostDerivativeE C*R)) ?_).trans ?_
  · filter_upwards [r.integrated e hc hr x w] with q hq
    rw [Real.norm_eq_abs]
    exact hq
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he (by unfold rowCostDerivativeE; positivity)).trans_eq ?_
    unfold gradientCostE
    ring

end Helmholtz.Simple.Upper
end
