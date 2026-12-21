import GeArcFresnel

/-!
Lemma 5.6, lines 1803 and 1832. Classification C.
A degree-six correction matches the central jet and both endpoint jets.
Two integrations by parts on this polynomial use no additional
derivative of the original amplitude.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

structure Sextic where
  p0 : ℝ
  p1 : ℝ
  p2 : ℝ
  p3 : ℝ
  p4 : ℝ
  p5 : ℝ
  p6 : ℝ

namespace Sextic
variable (p : Sextic)

def f (x : ℝ) :=
  p.p0 + p.p1*x + p.p2*x^2 + p.p3*x^3 + p.p4*x^4 + p.p5*x^5 + p.p6*x^6

def g (x : ℝ) :=
  p.p1 + 2*p.p2*x + 3*p.p3*x^2 + 4*p.p4*x^3 + 5*p.p5*x^4 + 6*p.p6*x^5

def h (x : ℝ) :=
  2*p.p2 + 6*p.p3*x + 12*p.p4*x^2 + 20*p.p5*x^3 + 30*p.p6*x^4

def hd (x : ℝ) :=
  6*p.p3 + 24*p.p4*x + 60*p.p5*x^2 + 120*p.p6*x^3

def d (x : ℝ) :=
  p.p1 + p.p2*x + p.p3*x^2 + p.p4*x^3 + p.p5*x^4 + p.p6*x^5

def v (x : ℝ) :=
  p.p2 + 2*p.p3*x + 3*p.p4*x^2 + 4*p.p5*x^3 + 5*p.p6*x^4

def r (x : ℝ) :=
  2*p.p3 + 3*p.p4*x + 4*p.p5*x^2 + 5*p.p6*x^3

def w (x : ℝ) :=
  3*p.p4 + 8*p.p5*x + 15*p.p6*x^2

theorem deriv_f (x : ℝ) : HasDerivAt p.f (p.g x) x := by
  have ht := (((((((hasDerivAt_const x (p.p0)).add
      ((hasDerivAt_id' x).const_mul (p.p1))).add
      (((hasDerivAt_id' x).pow 2).const_mul (p.p2))).add
      (((hasDerivAt_id' x).pow 3).const_mul (p.p3))).add
      (((hasDerivAt_id' x).pow 4).const_mul (p.p4))).add
      (((hasDerivAt_id' x).pow 5).const_mul (p.p5))).add
      (((hasDerivAt_id' x).pow 6).const_mul (p.p6)))
  unfold f g
  refine ht.congr_deriv ?_
  norm_num <;> ring

theorem deriv_g (x : ℝ) : HasDerivAt p.g (p.h x) x := by
  have ht := ((((((hasDerivAt_const x (p.p1)).add
      ((hasDerivAt_id' x).const_mul (2*p.p2))).add
      (((hasDerivAt_id' x).pow 2).const_mul (3*p.p3))).add
      (((hasDerivAt_id' x).pow 3).const_mul (4*p.p4))).add
      (((hasDerivAt_id' x).pow 4).const_mul (5*p.p5))).add
      (((hasDerivAt_id' x).pow 5).const_mul (6*p.p6)))
  unfold g h
  refine ht.congr_deriv ?_
  norm_num <;> ring

theorem deriv_h (x : ℝ) : HasDerivAt p.h (p.hd x) x := by
  have ht := (((((hasDerivAt_const x (2*p.p2)).add
      ((hasDerivAt_id' x).const_mul (6*p.p3))).add
      (((hasDerivAt_id' x).pow 2).const_mul (12*p.p4))).add
      (((hasDerivAt_id' x).pow 3).const_mul (20*p.p5))).add
      (((hasDerivAt_id' x).pow 4).const_mul (30*p.p6)))
  unfold h hd
  refine ht.congr_deriv ?_
  norm_num <;> ring

theorem deriv_d (x : ℝ) : HasDerivAt p.d (p.v x) x := by
  have ht := ((((((hasDerivAt_const x (p.p1)).add
      ((hasDerivAt_id' x).const_mul (p.p2))).add
      (((hasDerivAt_id' x).pow 2).const_mul (p.p3))).add
      (((hasDerivAt_id' x).pow 3).const_mul (p.p4))).add
      (((hasDerivAt_id' x).pow 4).const_mul (p.p5))).add
      (((hasDerivAt_id' x).pow 5).const_mul (p.p6)))
  unfold d v
  refine ht.congr_deriv ?_
  norm_num <;> ring

theorem deriv_r (x : ℝ) : HasDerivAt p.r (p.w x) x := by
  have ht := ((((hasDerivAt_const x (2*p.p3)).add
      ((hasDerivAt_id' x).const_mul (3*p.p4))).add
      (((hasDerivAt_id' x).pow 2).const_mul (4*p.p5))).add
      (((hasDerivAt_id' x).pow 3).const_mul (5*p.p6)))
  unfold r w
  refine ht.congr_deriv ?_
  norm_num <;> ring

#print axioms deriv_f
#print axioms deriv_g
#print axioms deriv_h
#print axioms deriv_d
#print axioms deriv_r
end Sextic
end Helmholtz.Simple.FiniteMorse.RealArc
end
