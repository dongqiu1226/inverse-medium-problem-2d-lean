import GeStationaryJetProducts

/-!
Lemma 5.7, lines 1721–1729 and 1878–1885. Classification C.
Raw optical data. The Boolean flag is false for the corrected field
P_c and true for the test field μP. The fields are extended by zero
outside the interior disk.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

abbrev RealEdge := Plane → ℝ → ℝ
abbrev Endpoints := PairX → Bool → ℝ

structure Optics where
  travel : RealEdge
  fromBoundary : RealEdge
  correction : RealEdge
  cosine : RealEdge
  jacobi : PairX → ℝ
  endpoint : Endpoints

def Optics.base (F : Optics) (x : Plane) (s : ℝ) :=
  (Real.sqrt (8*π*F.fromBoundary x s))⁻¹

def Optics.amplitude (F : Optics) (σ : Bool) (x : Plane) (s : ℝ) :=
  if σ then F.cosine x s*F.base x s else F.base x s

def Optics.next (F : Optics) (σ : Bool) (x : Plane) (s : ℝ) :=
  if σ then 0 else F.correction x s

open scoped Classical in
def Optics.field (F : Optics) (R k : ℝ) (σ : Bool) : Probe := fun x s ↦
  if x ∈ ball (0:Plane) R then
    wkb k (F.travel x s) (F.amplitude σ x s) (F.next σ x s) else 0

def Optics.phase (F : Optics) (q : PairX) (s : ℝ) :=
  F.travel q.1 s-F.travel q.2 s

def Optics.Regular (F : Optics) (R A : ℝ) : Prop :=
  1 ≤ A ∧ Measurable (Function.uncurry F.travel) ∧
  Measurable (Function.uncurry F.fromBoundary) ∧
  Measurable (Function.uncurry F.correction) ∧ Measurable (Function.uncurry F.cosine) ∧
  ∀ x ∈ ball (0:Plane) R, Controlled 3 A (F.base x) ∧
    Controlled 1 A (F.correction x) ∧ Controlled 3 A (F.cosine x)

def jetCost (A : ℝ) := (2:ℝ)^3*A*A

theorem jetCost_ge {A : ℝ} (ha : 1 ≤ A) : A ≤ jetCost A := by
  unfold jetCost
  nlinarith

variable {F : Optics} {R A : ℝ} {x : Plane}

theorem Optics.Regular.jet (h : F.Regular R A) (hx : x ∈ ball (0:Plane) R) (σ : Bool) :
    Controlled 3 (jetCost A) (F.amplitude σ x) ∧
    Controlled 1 (jetCost A) (F.next σ x) := by
  have hh := h.2.2.2.2.2 x hx
  have ht := jetCost_ge h.1
  cases σ
  · exact ⟨hh.1.mono ht,hh.2.1.mono ht⟩
  · exact ⟨hh.2.2.multiply hh.1,controlled_const 1 (0:ℝ)
      (by rw [norm_zero]; exact zero_le_one.trans (h.1.trans ht))⟩

#print axioms jetCost_ge
#print axioms Optics.Regular.jet
end Helmholtz.Paper.Stationary
end
