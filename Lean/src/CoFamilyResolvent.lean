import CoFamilyCompact

/-! Paper 2.2 → 4.5. Positive lower bound and convexity for all small
radii at once, including the limit family of all smoothed coefficients.
At no point do we replace an eventual interval by a single chosen sequence. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Paper.SmoothFamily
open Helmholtz.Concentration
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (NearBall LocalPotential)
open Helmholtz.WaveWindow.Control
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {N Z : Set Coef} {μ : Measure Plane} [IsProbabilityMeasure μ] {a D δ : ℝ}

theorem uniform_thickening (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (ha : 0 < a) (hu : a ≤ 1)
    (hc : LimitCompact N Z)
    (hn : ∀ n ∈ N, FirstBound n D ∧ flatOutside n 1)
    (hz : ∀ n ∈ Z, (FirstBound n D ∧ flatOutside n 1) ∧
      (∀ x, a ≤ n x) ∧ LocalThree n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ thickening μ N δ, Eligible (a/2) m ∧ LocalThree m := by
  by_contra! h
  let c := fun i : ℕ ↦ 1 / ((i:ℝ)+1)
  have hh (i : ℕ) : ∃ n ∈ N, ∃ r ∈ Icc 0 (c i),
      ¬(Eligible (a/2) (mollify μ r n) ∧ LocalThree (mollify μ r n)) := by
    obtain ⟨m,⟨n,hn,r,hr,rfl⟩,hbad⟩ := h (c i) (by unfold c; positivity)
    exact ⟨n,hn,r,hr,by tauto⟩
  choose f hf s hs hb using hh
  have hlim : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i ↦ (hs i).1) (fun i ↦ (hs i).2)
  obtain ⟨φ,hφ,m,hm,ht⟩ := hc f hf
  obtain ⟨hd,hm',hp⟩ := hz m hm
  obtain ⟨i,hi⟩ := (near_zero_eventually (f:=f ∘ φ) (s:=s ∘ φ)
    hμ ha hu (fun j ↦ hn _ (hf _)) hd hm' hp ht (hlim.comp hφ.tendsto_atTop)
    (fun i ↦ (hs (φ i)).1)).exists
  exact hb (φ i) hi

theorem common_family (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (ha : 0 < a) (hu : a ≤ 1)
    (hc : LimitCompact N Z) (hcl : LimitCompact Z Z)
    (hn : ∀ n ∈ N, FirstBound n D ∧ flatOutside n 1)
    (hz : ∀ n ∈ Z, (FirstBound n D ∧ flatOutside n 1) ∧
      (∀ x, a ≤ n x) ∧ LocalPotential n) :
    ∃ δ : ℝ, 0 < δ ∧ N ⊆ thickening μ N δ ∧
      LimitCompact (thickening μ N δ) (thickening μ Z δ) ∧
      (∀ m ∈ thickening μ N δ, Eligible (a/2) m ∧ LocalThree m) ∧
      (∀ m ∈ thickening μ Z δ, Eligible (a/2) m ∧ LocalThree m) := by
  have hz' := fun n h ↦ (hz n h).1
  have hp : ∀ n ∈ Z, (FirstBound n D ∧ flatOutside n 1) ∧
      (∀ x, a ≤ n x) ∧ LocalThree n :=
    fun n h ↦ ⟨hz' n h,(hz n h).2.1,local_three (hz n h).2.2⟩
  obtain ⟨t,ht,h₁⟩ := uniform_thickening hμ ha hu hc hn hp
  obtain ⟨s,hs,h₂⟩ := uniform_thickening hμ ha hu hcl hz' hp
  refine ⟨min t s,lt_min ht hs,subset_thickening (le_min ht.le hs.le),
    thickening_compact hc hn hz' _,?_,?_⟩
  · rintro m ⟨n,hn,r,hr,rfl⟩
    exact h₁ _ ⟨n,hn,r,⟨hr.1,hr.2.trans (min_le_left _ _)⟩,rfl⟩
  · rintro m ⟨n,hn,r,hr,rfl⟩
    exact h₂ _ ⟨n,hn,r,⟨hr.1,hr.2.trans (min_le_right _ _)⟩,rfl⟩

#print axioms uniform_thickening
#print axioms common_family
end Helmholtz.Paper.SmoothFamily
end
