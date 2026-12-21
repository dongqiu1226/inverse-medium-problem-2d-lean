import GeArcTriples

/-!
Lemma 5.6, lines 1780–1786 and 1827–1829. Classification C.
Quotient and square-root jets use implicit differentiation of the
identities qy = x and y² = x. Only compared orders enter each cost.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def Sample.ratio (X Y : Sample) : Sample :=
  let v := X.v / Y.v
  let d := (X.d - v*Y.d) / Y.v
  ⟨v,d,(X.dd - 2*d*Y.d - v*Y.dd) / Y.v⟩

def Sample.ratioCost (A B : Sample) (a : ℝ) : Sample :=
  let V := 2*A.v*reciprocalCost B.v a
  let D := 2*(A.d + 2*V*B.d)*reciprocalCost B.v a
  ⟨V,D,2*((A.dd + 2*(D+D)*B.d) + 2*V*B.dd)*reciprocalCost B.v a⟩

def Sample.root (X : Sample) : Sample :=
  let v := Real.sqrt X.v
  let d := X.d / (2*v)
  ⟨v,d,(X.dd - 2*d*d)/(2*v)⟩

def Sample.rootCost (A : Sample) (a : ℝ) : Sample :=
  let V := sqrtCost A.v a
  let U := reciprocalCost (V+V) (2*Real.sqrt a)
  let D := 2*A.d*U
  ⟨V,D,2*(A.dd + 2*(D+D)*D)*U⟩

variable {J : Prop} {a d : ℝ} {X X' Y Y' A B : Sample}

theorem Match.ratio (h : Match J A d X X') (g : Match J B d Y Y')
    (ha : 0 < a) (hy : a ≤ Y.v) (hy' : a ≤ Y'.v) (hd : 0 ≤ d) :
    Match J (A.ratioCost B a) d (X.ratio Y) (X'.ratio Y') := by
  have hv := h.1.div g.1 ha hy hy' hd
  have ht := (h.2.1.sub (hv.mul g.2.1)).div g.1 ha hy hy' hd
  exact ⟨hv,ht,fun hj ↦
    (((h.2.2 hj).sub (ht.two.mul g.2.1)).sub (hv.mul (g.2.2 hj))).div g.1 ha hy hy' hd⟩

theorem Match.root (h : Match J A d X X')
    (ha : 0 < a) (hx : a ≤ X.v) (hx' : a ≤ X'.v) (hd : 0 ≤ d) :
    Match J (A.rootCost a) d X.root X'.root := by
  have hv := h.1.sqrt ha hx hx' hd
  have hs : 0 < 2*Real.sqrt a := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx') (by norm_num : (0:ℝ) ≤ 2)
  have ht := h.2.1.div hv.two hs h₁ h₂ hd
  exact ⟨hv,ht,fun hj ↦ ((h.2.2 hj).sub (ht.two.mul ht)).div hv.two hs h₁ h₂ hd⟩

def jacSample (Q H : Sample) := Q.root.ratio H
def jacCost (Q H : Sample) (a : ℝ) := (Q.rootCost a).ratioCost H a

theorem Match.jacSample (h : Match J A d X X') (g : Match J B d Y Y')
    (ha : 0 < a) (hx : a ≤ X.v) (hx' : a ≤ X'.v)
    (hy : a ≤ Y.v) (hy' : a ≤ Y'.v) (hd : 0 ≤ d) :
    Match J (jacCost A B a) d (jacSample X Y) (jacSample X' Y') :=
  (h.root ha hx hx' hd).ratio g ha hy hy' hd

#print axioms Match.ratio
#print axioms Match.root
#print axioms Match.jacSample
end Helmholtz.Simple.FiniteMorse.RealArc
end
