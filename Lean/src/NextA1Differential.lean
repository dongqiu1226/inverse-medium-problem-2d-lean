import NextA1Words

/-!
The spatial grading of the ordinary left product formula.
A differentiated fixed symbol contributes a factor s for each X
derivative after x=sX. For a differentiated coefficient we retain the
whole derivative tensor of the rescaled metric. Undifferentiated
functions, reciprocal powers on an elliptic interval and momentum
derivatives are included in the bounded contraction coefficients.
-/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard

/-- A positive spatial degree. The argument is the order minus one. -/
inductive Jet
  | test (i : ℕ)
  | metric (i : ℕ)

def Jet.degree : Jet → ℕ
  | .test i => i+1
  | .metric i => i+1

def Jet.size (m : ℝ → Plane → ℝ) (h : ℝ) (z : Pair) : Jet → ℝ
  | .test i => unit h ^ (i+1)
  | .metric i =>
      ‖iteratedFDeriv ℝ (i+1) (P1S4Local.zoom (m h) 0 (unit h)) z.1‖

/-- A seminorm at degree j, after k further differentiations. The
number of spatial derivatives lies between j and j+k. The statement
contains no estimate of a derivative of m in terms of the scale. -/
def Differential (m : ℝ → Plane → ℝ) (h : ℝ) (z : Pair) (j k : ℕ) (C x : ℝ) : Prop :=
  ∃ n : ℕ, ∃ c : Fin n → ℝ, ∃ d : Fin n → List Jet,
    (∀ i, j ≤ ((d i).map Jet.degree).sum ∧ ((d i).map Jet.degree).sum ≤ j+k) ∧
    ∑ i, |c i| ≤ C ∧ x ≤ ∑ i, |c i| * ((d i).map (Jet.size m h z)).prod

variable {m : ℝ → Plane → ℝ} {z : Pair} {h C x : ℝ} {J j k N : ℕ}

theorem test_power (i : ℕ) : Charge m h J (unit h ^ (i+1)) := by
  induction i with
  | zero => simpa using (Charge.test (m:=m) (h:=h) (J:=J))
  | succ i ih =>
    rw [pow_succ]
    exact .mul ih .test

theorem Jet.charged (a : Jet) (ha : a.degree ≤ J) :
    Charge m h J (Jet.size m h z a) := by
  cases a with
  | test i => exact test_power i
  | metric i => exact .metric (Nat.succ_le_succ (Nat.zero_le i)) ha z.1

theorem jet_product (d : List Jet) (hpos : 0 < (d.map Jet.degree).sum)
    (hJ : (d.map Jet.degree).sum ≤ J) :
    Charge m h J ((d.map (Jet.size m h z)).prod) := by
  induction d with
  | nil => simp at hpos
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons] at hJ
    rw [List.map_cons,List.prod_cons]
    have ha := a.charged (m:=m) (h:=h) (z:=z)
      (show a.degree ≤ J from (Nat.le_add_right _ _).trans hJ)
    cases t with
    | nil => simpa using ha
    | cons b t =>
      apply Charge.mul ha
      apply ih
      · have hb : 0 < b.degree := by cases b <;> simp [Jet.degree]
        rw [List.map_cons,List.sum_cons]
        exact hb.trans_le (Nat.le_add_right _ _)
      exact (Nat.le_add_left _ _).trans hJ

theorem Differential.monomials (d : Differential m h z j k C x)
    (hj : 0 < j) (hJ : j+k ≤ J) : Monomials m h J C x := by
  obtain ⟨n,c,p,hp,hc,hx⟩ := d
  refine ⟨n,fun i => |c i|,fun i => ((p i).map (Jet.size m h z)).prod,?_,hc,hx⟩
  intro i
  exact ⟨abs_nonneg _,jet_product _ (hj.trans_le (hp i).1) ((hp i).2.trans hJ)⟩

/-- Arbitrary-order expansion after the first two explicit terms.
Both the truncation length and the number of requested seminorms
are free. -/
def Series (m : ℝ → Plane → ℝ) (h : ℝ) (L N : ℕ) (C : ℝ) (X X₀ : Op) : Prop :=
  ∃ a : ℕ → Pair → ℂ,
    (∀ i < L, ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) ∧
      ∀ k ≤ N, ∀ z, Differential m h z (i+2) k C
        ‖iteratedFDeriv ℝ k (a i ∘ scalePhase h) z‖) ∧
    ‖X - (X₀ + ∑ i ∈ Finset.range L,
      P1S4Moving.gap h^(i+2) • leftComplex h (a i))‖ ≤ C*P1S4Moving.gap h^(L+2)

/-- Since ρ=39/40, retaining degrees 2 through 41 leaves a degree
42 remainder, independently of the CV seminorm index. -/
theorem Series.truncate {X Y : Op} (hs : Series m h 40 N C X Y) :
    LocalExpansion m h (41+N) N C X Y := by
  obtain ⟨a,ha,he⟩ := hs
  refine ⟨a,?_,he⟩
  intro i hi
  obtain ⟨hd,hk,hb⟩ := ha i hi
  exact ⟨hd,hk,fun k hk z => (hb k hk z).monomials (by omega) (by omega)⟩

end Helmholtz.StaticConstruction.Standard
end
