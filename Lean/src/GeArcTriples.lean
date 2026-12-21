import GeArcDivisionBound

/-!
Lemma 5.6, lines 1785–1791 and 1820–1829. Classification C.
Three real entries describe a value and its first two derivatives.
The Prop parameter J selects whether second derivatives are compared.
No bound on a third derivative is built into the data.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

structure Sample where
  v : ℝ
  d : ℝ
  dd : ℝ

def Sample.uniform (M : ℝ) : Sample := ⟨M,M,M⟩
def Sample.size (A : Sample) := max A.v (max A.d A.dd)
def Sample.prod (X Y : Sample) : Sample :=
  ⟨X.v*Y.v,X.d*Y.v + X.v*Y.d,
    (X.dd*Y.v + X.d*Y.d) + (X.d*Y.d + X.v*Y.dd)⟩
def Sample.prodCost (A B : Sample) : Sample :=
  ⟨2*A.v*B.v,2*A.d*B.v + 2*A.v*B.d,
    (2*A.dd*B.v + 2*A.d*B.d) + (2*A.d*B.d + 2*A.v*B.dd)⟩

def Match (J : Prop) (A : Sample) (d : ℝ) (X Y : Sample) :=
  Coupled A.v d X.v Y.v ∧ Coupled A.d d X.d Y.d ∧ (J → Coupled A.dd d X.dd Y.dd)

variable {J : Prop} {d : ℝ} {X X' Y Y' A B : Sample}

theorem Match.prod (h : Match J A d X X') (g : Match J B d Y Y') :
    Match J (A.prodCost B) d (X.prod Y) (X'.prod Y') :=
  ⟨h.1.mul g.1,(h.2.1.mul g.1).add (h.1.mul g.2.1),fun hj ↦
    (((h.2.2 hj).mul g.1).add (h.2.1.mul g.2.1)).add
      ((h.2.1.mul g.2.1).add (h.1.mul (g.2.2 hj)))⟩

theorem Match.size (h : Match J A d X Y) (hd : 0 ≤ d) :
    Match J (Sample.uniform A.size) d X Y :=
  ⟨h.1.mono (le_max_left _ _) hd,
    h.2.1.mono ((le_max_left _ _).trans (le_max_right _ _)) hd,
    fun hj ↦ (h.2.2 hj).mono ((le_max_right _ _).trans (le_max_right _ _)) hd⟩

def Sample.weight (M W : Sample) : Sample :=
  ⟨M.v, M.d*W.v, (M.dd*W.v + M.d*W.d)*W.v⟩

def Sample.weightCost (A B : Sample) : Sample :=
  ⟨A.v, 2*A.d*B.v, 2*(2*A.dd*B.v + 2*A.d*B.d)*B.v⟩

theorem Match.weight (h : Match J A d X X') (g : Match J B d Y Y') :
    Match J (A.weightCost B) d (X.weight Y) (X'.weight Y') :=
  ⟨h.1,h.2.1.mul g.1,fun hj ↦ (((h.2.2 hj).mul g.1).add (h.2.1.mul g.2.1)).mul g.1⟩

def sampled (A W : Sample) := (A.prod W).weight W
def sampleCost (M N : Sample) := (M.prodCost N).weightCost N

theorem Match.sampled (h : Match J A d X X') (g : Match J B d Y Y') :
    Match J (sampleCost A B) d (sampled X Y) (sampled X' Y') :=
  (h.prod g).weight g

#print axioms Match.prod
#print axioms Match.size
#print axioms Match.weight
#print axioms Match.sampled
end Helmholtz.Simple.FiniteMorse.RealArc
end
