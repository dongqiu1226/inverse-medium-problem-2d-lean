import DeliveryA
import Helmholtz.InstabilityRates

noncomputable section
open Set Filter Helmholtz.Data
open scoped Topology
namespace Helmholtz.Main

/-- Lines 216–222. The tail bounds need not be uniform in the medium. -/
theorem bounded_mismatch {F : Forward} {k₀ : ℝ} {a b free : Medium}
    (ha : ContinuousOn (F a) (Ici k₀)) (hb : ContinuousOn (F b) (Ici k₀))
    {A B : ℝ} (ta : ∀ᶠ k in atTop, mismatch F a free k ≤ A)
    (tb : ∀ᶠ k in atTop, mismatch F b free k ≤ B) :
    BddAbove (mismatch F a b '' Ici k₀) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ta.and tb)
  have hc : ContinuousOn (mismatch F a b) (Icc k₀ T) :=
    (ha.sub hb).norm.mono Icc_subset_Ici_self
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max C (A+B), ?_⟩
  rintro _ ⟨k,hk,rfl⟩
  rcases le_total k T with h | h
  · exact (hC (mem_image_of_mem _ (show k ∈ Icc k₀ T from ⟨hk,h⟩))).trans (le_max_left _ _)
  obtain ⟨ha',hb'⟩ := hT k h
  have ht := norm_sub_le (F a k - F free k) (F b k - F free k)
  rw [sub_sub_sub_cancel_right] at ht
  exact (ht.trans (add_le_add ha' hb')).trans (le_max_right _ _)

theorem full_data {F : Forward} {S : Set Medium} {free : Medium}
    {k₀ K₀ α σ s r q : ℝ}
    (h : stabilityStatement S F k₀ K₀ α σ s r q) (hs : 0 < s)
    (hc : ∀ a ∈ S, ContinuousOn (F a) (Ici k₀))
    (ht : ∀ a ∈ S, ∃ A : ℝ, ∀ᶠ k in atTop, mismatch F a free k ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ b ∈ S,
      energyError a b ≤ C * maximum (mismatch F a b) (Ici k₀) := by
  obtain ⟨C,hC,H⟩ := all_frequencies h hs
  refine ⟨C,hC,?_⟩
  intro a ha b hb
  obtain ⟨A,ta⟩ := ht a ha
  obtain ⟨B,tb⟩ := ht b hb
  exact H a ha b hb (bounded_mismatch (hc a ha) (hc b hb) ta tb)
end Helmholtz.Main

namespace Helmholtz.Instability

/-- Line 324. The omitted portion tends to zero in relative length
even though it eventually contains the entire detection band. -/
theorem coverage_and_detection {X : Type*} {g : X → ℝ} {e : X → ℝ → ℝ}
    {x : ℝ → X} {N : ℝ → ℝ} (h : CriticalRates g e x N)
    {β a b : ℝ} (hp : 0 < β) (hu : β < 1) (ha : 0 < a) (k₀ : ℝ) :
    Tendsto (fun K : ℝ => (K - K^β)/(K-k₀)) atTop (𝓝 1) ∧
    ∀ᶠ K : ℝ in atTop, Icc (a*N K) (b*N K) ⊆ Ico k₀ (K^β) := by
  constructor
  · have ht : Tendsto (fun K : ℝ => K^(β-1)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hu)
    have hi := (tendsto_inv_atTop_zero : Tendsto (fun K : ℝ => K⁻¹) atTop (𝓝 0)).const_mul k₀
    have h₁ : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hd := (h₁.sub ht).div (h₁.sub hi) (by norm_num)
    simp only [mul_zero,sub_zero,div_one] at hd
    apply hd.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop k₀] with K hk hk'
    change (1 - K^(β-1))/(1 - k₀*K⁻¹) = _
    rw [Real.rpow_sub_one hk.ne', ← div_eq_mul_inv,
      ← div_self hk.ne']
    rw [← sub_div, ← sub_div]
    have hn := (sub_pos.mpr hk').ne'
    field_simp
  · filter_upwards [detection_below_window (b:=b) h hp,
      h.2.2.1.eventually (eventually_ge_atTop (k₀/a))] with K hb hk
    intro k hk'
    exact ⟨((div_le_iff₀' ha).mp hk).trans hk'.1, hk'.2.trans_lt hb⟩
end Helmholtz.Instability
end
