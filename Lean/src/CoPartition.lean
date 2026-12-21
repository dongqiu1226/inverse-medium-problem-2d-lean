import CoProtectedEnergy

/- Paper 4.5 (1037–1059). The finite smooth partition theorem is
a classical input on Euclidean space. No scattering or rate appears
in this input. The closed balls used for separation are strictly
larger than the supports. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut


open scoped ContDiff
abbrev Sym := Phase → ℝ

def smoothCover : Prop :=
  ∀ (A : Set Phase), IsCompact A → ∀ (I : Finset Phase) (O : Phase → Set Phase),
    (∀ i ∈ I, IsOpen (O i)) → A ⊆ ⋃ i ∈ I, O i →
    ∃ f : Phase → Sym, (∀ i ∈ I, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧
         tsupport (f i) ⊆ O i) ∧
      A ⊆ interior {z : Phase | ∑ i ∈ I, f i z = 1}

def coneSupport (a : Sym) : Prop :=
  ∀ x ∈ tsupport a, ∀ y ∈ tsupport a,
    1 ≤ ‖‖x.2‖⁻¹ • x.2 + ‖y.2‖⁻¹ • y.2‖

def enlargedGap {ι : Type*} (F : ι → ℝ → Phase → Phase) (τ T : ℝ)
    (a : Sym) : Prop :=
  ∃ (d : ℝ) (O : Set Phase), 0 < d ∧ IsOpen O ∧ tsupport a ⊆ O ∧
    ∀ x ∈ O, ∀ y ∈ O, ∀ i, ∀ t ∈ awayTimes τ T, d ≤ dist (F i t x) y

theorem subordinate {ι : Type*}
    {F : ι → ℝ → Phase → Phase} {A K : Set Phase} {τ T d r : ℝ}
    {I : Finset Phase} (partition : smoothCover)
    (hc : IsCompact A) (ha : A ⊆ interior K) (hd : 0 < d) (hr : 0 < r)
    (hcov : K ⊆ ⋃ z ∈ I, ball z (r/2)) (hg : ∀ z, goodPatch F K τ T d r z) :
    ∃ f : Phase → Sym, (∀ i ∈ I, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧
        tsupport (f i) ⊆ K ∧ coneSupport (f i) ∧ enlargedGap F τ T (f i)) ∧
      A ⊆ interior {z : Phase | ∑ i ∈ I, f i z = 1} := by
  let O := fun z => ball z r ∩ interior K
  have hopen : ∀ i ∈ I, IsOpen (O i) := fun i _ => isOpen_ball.inter isOpen_interior
  have hsub : A ⊆ ⋃ i ∈ I, O i := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hcov (interior_subset (ha hx)))
    refine mem_iUnion₂.mpr ⟨i,hi,?_,ha hx⟩
    exact mem_ball.mpr ((mem_ball.mp hxi).trans (by linarith))
  obtain ⟨f,hf,he⟩ := partition A hc I O hopen hsub
  refine ⟨f,?_,he⟩
  intro i hi
  obtain ⟨hs,ht,ho⟩ := hf i hi
  have hh (x : Phase) (hx : x ∈ O i) (y : Phase) (hy : y ∈ O i) :=
    hg i x (interior_subset hx.2) (mem_ball.mp hx.1).le y (interior_subset hy.2)
      (mem_ball.mp hy.1).le
  exact ⟨hs,ht,fun z hz => interior_subset (ho hz).2,
    fun x hx y hy => (hh x (ho hx) y (ho hy)).1,
    d,O i,hd,hopen i hi,ho,fun x hx y hy => (hh x hx y hy).2⟩

def spatialOne («λ₀» : Plane → ℝ) (L : ℝ) := ∀ x, ‖x‖ ≤ L → «λ₀» x = 1

def complementSymbol («λ₀» : Plane → ℝ) (s : Sym) : Sym := fun z => «λ₀» z.1 - s z

theorem complement_empty {I : Finset Phase} {f : Phase → Sym}
    {«λ₀» : Plane → ℝ} {A : Set Phase} {L : ℝ}
    (hcutoff : spatialOne «λ₀» L)
    (hs : A ⊆ interior {z : Phase | ∑ i ∈ I, f i z = 1}) :
    ∀ z ∈ A, ‖z.1‖ < L → z ∉ tsupport (complementSymbol «λ₀» (∑ i ∈ I, f i)) := by
  intro z hz hL
  have hd : ∀ᶠ y : Phase in 𝓝 z, ‖y.1‖ < L :=
    (isOpen_lt continuous_fst.norm continuous_const).mem_nhds hL
  have hu : ∀ᶠ y : Phase in 𝓝 z, ∑ i ∈ I, f i y = 1 := mem_interior_iff_mem_nhds.mp (hs hz)
  change z ∉ closure (Function.support _)
  rw [mem_closure_iff_frequently]
  apply not_not.mpr
  filter_upwards [hd,hu] with y hy ht
  simp [Function.mem_support,complementSymbol,Finset.sum_apply,hcutoff y.1 hy.le,ht]

#print axioms subordinate
#print axioms complement_empty
end Helmholtz.Paper.SmoothRows
end
