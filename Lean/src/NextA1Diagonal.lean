import NextA1StaticProduct

/-! Specialize the static two-amplitude formula. The skew part cancels
on the diagonal and the constant part of either cutoff is idempotent.
The two mixed first-order contractions keep opposite signs. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test Helmholtz.P1S4Exterior Helmholtz.P1S4Evolution
open scoped ContDiff SchwartzMap
namespace Helmholtz.StaticConstruction.Standard

variable {m : ℝ → Plane → ℝ} {h : ℝ}

def exterior (A : StaticTest) : ℝ := if A.flipped then 1 else 0

def inside (A : StaticTest) (y : Index) : Pair → ℝ :=
  if A.flipped then (-1:ℝ) • A.raw y else A.raw y

theorem inside_smooth (A : StaticTest) : ContDiff ℝ ∞ (Function.uncurry (inside A)) := by
  unfold Function.uncurry inside
  by_cases ht : A.flipped = true
  · simpa only [ht,if_true,Pi.smul_apply,neg_one_smul] using!
      A.smooth.neg
  simpa only [if_neg ht] using! A.smooth

theorem inside_limited (A : StaticTest) : ∃ R, ∀ y ∈ A.K, Limited R (inside A y) := by
  obtain ⟨R,hr⟩ := A.finite
  refine ⟨R,?_⟩
  intro y hy
  unfold inside
  split
  · exact (hr y hy).smul _
  exact hr y hy

theorem inside_test (A : StaticTest) (y : Index) :
    plusConstant (exterior A) (inside A y) = A.value y := by
  funext z
  cases ht : A.flipped <;>
    simp [plusConstant,inside,exterior,StaticTest.value,ht,sub_eq_add_neg]

theorem inside_action (A : StaticTest) (hh : 0 < h) {y : Index} (hy : y ∈ A.K) :
    quantizeConstant h (exterior A) (inside A y) = A.operatorAt y h := by
  obtain ⟨R,hr⟩ := A.finite
  unfold quantizeConstant inside exterior StaticTest.operatorAt
  by_cases ht : A.flipped = true
  · rw [if_pos ht,if_pos ht,if_pos ht,action_smul hh (hr y hy),neg_one_smul,one_smul,
      sub_eq_add_neg]
  simp [ht]

theorem ext_term (A : StaticTest) (Q : Op) :
    (exterior A * exterior A) • Q = if A.flipped then Q else 0 := by
  cases ht : A.flipped <;> simp [exterior,ht]

theorem constant_sq (A : StaticTest) : exterior A * exterior A = exterior A := by
  cases ht : A.flipped <;> simp [exterior,ht]

theorem square (A : StaticTest) (y : Index) : A.value y * A.value y = A.squareAt y := by
  funext z
  simp only [Pi.mul_apply,StaticTest.squareAt,pow_two]

theorem diagonal (A : StaticTest) (y : Index) (h : ℝ) (Q : Op) (q : Pair → ℝ) :
    commonTerm h Q q (A.value y) (A.value y) (exterior A * exterior A) =
      A.common y h Q q := by
  unfold commonTerm
  dsimp only
  rw [ext_term,skew_self,add_zero,square,constant_sq]
  rfl

theorem contractions (A : StaticTest) (y : Index) (h : ℝ) (Q : Op) {q : Pair → ℝ}
    {V : Pair → Pair} (hv : Canonical q V) :
    firstLeft h Q q (A.value y) (A.value y) (exterior A * exterior A) =
      A.common y h Q q - Complex.I • (h • action h (A.horizontal y V)) ∧
    firstRight h Q q (A.value y) (A.value y) (exterior A * exterior A) =
      A.common y h Q q + Complex.I • (h • action h (A.vertical y V)) := by
  unfold firstLeft firstRight
  rw [diagonal,square,identify hv]
  exact ⟨rfl,rfl⟩

theorem SpectralProducts.symbols (law : SpectralProducts) : SymbolExpansion := by
  intro m hm g hg A N
  obtain ⟨C,hC,he⟩ := law m (elliptic hm) g hg A.K A.compact (inside A) (inside A)
    (inside_smooth A) (inside_smooth A) (inside_limited A) (inside_limited A)
    (exterior A) (exterior A) 40 N
  refine ⟨41+N,C,hC,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h hh hp V hv y hy
  have hh' : 0 < h := hp
  have hproduct := hh y hy
  let Q := smooth (P1S4Resolvent.resolvent (m h) h) g
  obtain ⟨hl,hr⟩ := contractions A y h Q hv
  dsimp only at hproduct
  rw [inside_action A hh' hy,inside_test,hl,hr] at hproduct
  exact ⟨hproduct.1.truncate,hproduct.2.truncate⟩

end Helmholtz.StaticConstruction.Standard
end
