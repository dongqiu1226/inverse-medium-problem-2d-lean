import CnCut

/- Uploaded draft, Lemma 4.5, lines 1047–1057. C.
The diagonal majorant has integral at most 2/h, uniformly in the
support of the time cutoff. Work on a compact real interval and
compute the two primitives separately at the cusp. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

def diagMass (h t : ℝ) := 1 / (h+|t|)^2

theorem diagMass_pos {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 < diagMass h t := by
  unfold diagMass
  positivity

theorem diagMass_cont {h : ℝ} (hh : 0 < h) : Continuous (diagMass h) :=
  continuous_const.div (continuous_const.add continuous_abs |>.pow 2)
    (fun t => by positivity)

theorem time_pos_integral {h T : ℝ} (hh : 0 < h) (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, diagMass h t) = 1/h-1/(h+T) := by
  have hd (t : ℝ) (hs : t ∈ uIcc (0:ℝ) T) :
      HasDerivAt (fun x : ℝ => -(1/(h+x))) (diagMass h t) t := by
    rw [uIcc_of_le ht] at hs
    have hp : 0 < h+t := by linarith [hs.1]
    have H := (((hasDerivAt_id' t).const_add h).inv hp.ne').neg
    rw [neg_div, neg_neg] at H
    simpa only [diagMass,abs_of_nonneg hs.1,one_div] using! H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((diagMass_cont hh).intervalIntegrable _ _),add_zero]
  ring

theorem time_neg_integral {h T : ℝ} (hh : 0 < h) (ht : 0 ≤ T) :
    (∫ t in -T..(0:ℝ), diagMass h t) = 1/h-1/(h+T) := by
  have hd (t : ℝ) (hs : t ∈ uIcc (-T) (0:ℝ)) :
      HasDerivAt (fun x : ℝ => 1/(h-x)) (diagMass h t) t := by
    rw [uIcc_of_le (neg_nonpos.mpr ht)] at hs
    have hp : 0 < h-t := by linarith [hs.2]
    have H := ((hasDerivAt_id' t).const_sub h).inv hp.ne'
    simpa [diagMass,abs_of_nonpos hs.2,one_div,sub_eq_add_neg] using! H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((diagMass_cont hh).intervalIntegrable _ _),sub_zero,sub_neg_eq_add]

theorem diagMass_integral {h T : ℝ} (hh : 0 < h) (ht : 0 ≤ T) :
    (∫ t in -T..T, diagMass h t) ≤ 2/h := by
  have hi := diagMass_cont hh
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (-T) 0) (hi.intervalIntegrable 0 T),
    time_neg_integral hh ht,time_pos_integral hh ht]
  rw [show (2:ℝ)/h = 1/h + 1/h by ring]
  exact add_le_add (sub_le_self _ (by positivity)) (sub_le_self _ (by positivity))

theorem diagMass_four {h t : ℝ} (hh : 0 < h) :
    (diagMass h t)^2 = (h⁻¹)^4 * ((1+|t|/h)^4)⁻¹ := by
  have ht : 0 < h+|t| := by positivity
  rw [show 1+|t|/h = (h+|t|)/h by field_simp,diagMass]
  field_simp

theorem rapid_diagonal {W : ℝ → ℂ} {h C t : ℝ}
    (hh : 0 < h) (hc : 0 ≤ C)
    (hstar : W (-t) = conj (W t))
    (hpair : ‖W t * W (-t)‖ ≤ C^2 * ((h⁻¹)^4 * ((1+|t|/h)^4)⁻¹)) :
    ‖W t‖ ≤ C*diagMass h t := by
  rw [hstar,norm_mul,Complex.norm_conj,← sq,← diagMass_four hh,← mul_pow] at hpair
  exact le_of_sq_le_sq hpair (mul_nonneg hc (diagMass_pos hh t).le)

#print axioms diagMass_pos
#print axioms diagMass_cont
#print axioms time_pos_integral
#print axioms time_neg_integral
#print axioms diagMass_integral
#print axioms diagMass_four
#print axioms rapid_diagonal
end Helmholtz.Paper.SmoothRows
end
