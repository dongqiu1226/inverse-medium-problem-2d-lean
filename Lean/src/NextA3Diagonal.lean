import NextA3Tail

/-! Strong diagonal choice for the different orders in LongTail.
It is not enough to find a possibly different patch family for each
order, or to fix the constant after the order. Test the proposed costs
simultaneously on a single decreasing sequence, and only then choose a
finite order tending to infinity at the small parameter. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter
open scoped Real Topology

variable {I : Type*}

/-- No injectivity assumption on the map selecting the medium. The
sampled scales are distinct, so the selector extends to all scales. -/
theorem sample_bad {R : ℕ → ℝ → I → Prop}
    (hR : ∀ k : ℕ, ∀ D : ℝ, 0 < D → ∃ h ∈ Ioo 0 D, ∃ i, R k h i) :
    ∃ σ : ℝ → I, ∀ k : ℕ, ∀ D : ℝ, 0 < D → ∃ h ∈ Ioo 0 D, R k h (σ h) := by
  classical
  let P := Ioi (0:ℝ)
  have step (n : ℕ) (x : P) : ∃ y : P, (y:ℝ) < (x:ℝ) ∧
      (y:ℝ) < 1/(((Nat.unpair n).2:ℝ)+1) ∧ ∃ i, R (Nat.unpair n).1 y i := by
    have hx : 0 < (x:ℝ) := x.property
    obtain ⟨t,⟨ht,ht'⟩,i,hi⟩ := hR (Nat.unpair n).1
      (min (x:ℝ) (1/(((Nat.unpair n).2:ℝ)+1))) (by positivity)
    exact ⟨⟨t,ht⟩,(lt_min_iff.mp ht').1,(lt_min_iff.mp ht').2,i,hi⟩
  choose g hg using step
  let u : ℕ → P := Nat.rec (motive:=fun _ => ↥P) ⟨1,by change (0 : ℝ) < 1; norm_num⟩ g
  let t : ℕ → ℝ := fun n => (u (n+1):ℝ)
  have hu : StrictAnti t := strictAnti_nat_of_succ_lt
    (fun n => (hg (n+1) (u (n+1))).1)
  have hb (n : ℕ) : t n < 1/(((Nat.unpair n).2:ℝ)+1) := (hg n (u n)).2.1
  have hi (n : ℕ) : ∃ i, R (Nat.unpair n).1 (t n) i := (hg n (u n)).2.2
  choose i hi' using hi
  have ext (x : ℝ) : ∃ j : I, ∀ n, t n = x → j = i n := by
    by_cases he : ∃ n, t n = x
    · obtain ⟨n,rfl⟩ := he
      exact ⟨i n,fun m hm => congrArg i (hu.injective hm).symm⟩
    exact ⟨i 0,fun n hn => (he ⟨n,hn⟩).elim⟩
  choose σ hσ using ext
  refine ⟨σ,?_⟩
  intro k D hD
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hD)).exists
  refine ⟨t (Nat.pair k j),⟨(u (Nat.pair k j+1)).property,?_⟩,?_⟩
  · have h := hb (Nat.pair k j)
    rw [Nat.unpair_pair] at h
    exact h.trans hj
  rw [hσ _ (Nat.pair k j) rfl]
  simpa only [Nat.unpair_pair] using hi' (Nat.pair k j)

/-- The common cost works for all natural orders. Only the scale
threshold is order dependent. Monotonicity of the data in the cost is
unnecessary, because the trajectory result is stated for all larger
costs, allowing the envelope to be rebuilt. -/
theorem common_cost {Q : I → ℝ → ℝ → ℕ → Prop}
    (H : ∀ σ : ℝ → I, ∃ C₀ : ℝ, ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ C : ℝ, C₀ ≤ C → Q (σ h) h C k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, Q i h C k := by
  classical
  by_contra bad
  have fail (n : ℕ) : ∃ k : ℕ, ∀ D : ℝ, 0 < D →
      ∃ h ∈ Ioo 0 D, ∃ i, ¬ Q i h ((n:ℝ)+1) k := by
    by_contra! good
    refine bad ⟨(n:ℝ)+1,by positivity,?_⟩
    intro k
    obtain ⟨D,hD,hg⟩ := good k
    exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨D,hD,fun h hh => hg h hh⟩
  choose k hk using fail
  obtain ⟨σ,hσ⟩ := sample_bad
    (R:=fun n h i => ¬ Q i h ((n:ℝ)+1) (k n)) hk
  obtain ⟨B,hB⟩ := H σ
  obtain ⟨n,hn⟩ := exists_nat_gt B
  obtain ⟨D,hD,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hB (k n))
  obtain ⟨h,hh,hnq⟩ := hσ n D hD
  exact hnq (hs hh ((n:ℝ)+1) (by linarith))

theorem diagonal_orders {Q : I → ℝ → ℝ → ℕ → Prop}
    (H : ∀ σ : ℝ → I, ∃ C₀ : ℝ, ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ C : ℝ, C₀ ≤ C → Q (σ h) h C k) :
    ∃ (C h₀ : ℝ) (r : ℝ → ℕ), 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      Tendsto r (𝓝[>] 0) atTop ∧ ∀ i h, 0 < h → h < h₀ → Q i h C (r h) := by
  classical
  obtain ⟨C,hC,hq⟩ := common_cost H
  let r := fun h : ℝ => Nat.findGreatest (fun k => ∀ i, Q i h C k) ⌊h⁻¹⌋₊
  obtain ⟨D,hD,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hq 0)
  refine ⟨C,min D 1,r,hC,lt_min hD zero_lt_one,min_le_right _ _,tendsto_atTop.2 ?_,?_⟩
  · intro n
    have hi : Tendsto (fun h : ℝ => h⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    filter_upwards [hi.eventually (eventually_ge_atTop (n:ℝ)),hq n] with h hh hn
    exact Nat.le_findGreatest (P:=fun k => ∀ i, Q i h C k) (Nat.le_floor hh) hn
  intro i h hh ht
  have h₀ : ∀ j, Q j h C 0 := hs ⟨hh,ht.trans_le (min_le_left _ _)⟩
  exact Nat.findGreatest_spec (P:=fun k => ∀ j, Q j h C k) (Nat.zero_le _) h₀ i

end Helmholtz.Nontrapping.ShellGain.Late
end
