import HourDPointGain

/-!
Uniform coercivity and first-derivative bounds are consequences of
compactness at h = 0. Apply them before selecting either the delay
time or the outgoing symbol. The output permits media depending
arbitrarily on h, including diagonal subsequences.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane Medium)
open Helmholtz.Interfaces (Smoothing LimitUniqueness Trajectory)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Bounds)
open Helmholtz.P1S4Exterior (SymbolRules)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Exit exit_family)
namespace Helmholtz.HourD.Flight

variable {G : ClassAt} {a b S : ℝ} {χ : ℝ → ℝ}

theorem common_bound (hg : compactEscape G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m ∈ G h, Bounds m C := by
  suffices ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ h ∈ Ioc (0:ℝ) δ,
      ∀ m ∈ G h, Bounds m (N+1) by
    obtain ⟨N,δ,hδ,h⟩ := this
    refine ⟨N+1,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hδ)] with s hs ht using h s ⟨hs,le_of_lt ht⟩
  by_contra! h
  let r (i : ℕ) := 1/((i:ℝ)+1)
  choose s hs m hm hbad using fun i => h i (r i) (by unfold r; positivity)
  have hlim : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => (hs i).1⟩
    exact squeeze_zero (fun i => (hs i).1.le) (fun i => (hs i).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,u,D,hφ,ht,hu,_⟩ := hg s hlim m hm
  obtain ⟨N,hN⟩ := exists_nat_gt (2*D)
  obtain ⟨i,hi,hb⟩ := ((eventually_ge_atTop N).and (hu.eventually ht)).exists
  have h₁ : (N:ℝ) ≤ φ i := Nat.cast_le.mpr (hi.trans (hφ.id_le i))
  have h₂ : 2*D ≤ (φ i:ℝ)+1 := by linarith
  exact hbad (φ i) ⟨by simp, hb.pos,fun x => (hb.upper x).trans h₂,
    fun x => (hb.inv x).trans h₂,fun x => (hb.grad x).trans h₂⟩

theorem common_exit (hg : compactEscape G) (hs : 3/2 < S)
    (ha : 0 < a) (hb : 0 < b) (hχ : tsupport χ ⊆ Icc a b)
    (H : P1S4Profile.Profile χ) (rules : SymbolRules)
    (law : Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal.CosineLaw) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ «ω» : ℝ → ℝ,
      (∀ t ∈ Ioc 0 T, deriv «ω» t ≠ 0 → T₀ ≤ t) →
      ∀ (m : ℝ → Plane → ℝ) (Ψ : ℝ → ℝ → Plane × Plane → Plane × Plane) (d : ℝ),
      Smoothing m → LimitUniqueness m →
      (∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ G h ∧ Eligible d (m h)) →
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ q, Trajectory (m h) q (fun t => Ψ h t q)) →
      Nonempty (Exit m χ «ω» S T) := by
  obtain ⟨C,hC,hb'⟩ := common_bound hg
  obtain ⟨T₀,hT,h⟩ := exit_family hg hC hs ha hb hχ H rules law
  refine ⟨T₀,hT,?_⟩
  intro T ht «ω» hω m Ψ d hm hu he hf
  apply h T ht «ω» hω m Ψ hm hu _ hf
  filter_upwards [hb',he] with s hb hs
  exact ⟨hs.1,hb _ hs.1,hs.2.1,hs.2.2.2⟩

#print axioms common_bound
#print axioms common_exit
end Helmholtz.HourD.Flight
end
