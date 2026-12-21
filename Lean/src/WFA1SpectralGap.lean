import Helmholtz.P1S4RuleClosure

/-! Lemma 4.2, static separation. The gap is uniform for the actual
variable coefficients on a compact phase set, before any expansion order
is selected. This is a symbol estimate, not an operator remainder. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Selection
open Helmholtz.P1S4Exterior Helmholtz.P1S4Moving
open scoped ContDiff
namespace Helmholtz.WFA1

def defect (a : Plane → ℝ) (z : Pair) (E : ℝ) := ‖z.2‖^2 - a z.1 * E

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ}
    {K : Set Pair} {F : Set ℝ}

set_option maxHeartbeats 600000 in
theorem limit_gap (ha : Continuous a) (hp : ∀ x, 0 < a x)
    (hk : IsCompact K) (hf : IsCompact F) (hs : ∀ z ∈ K, level a z ∉ F) :
    ∃ c > 0, ∀ z ∈ K, ∀ E ∈ F, c ≤ |defect a z E| := by
  let D := fun u : Pair × ℝ => |defect a u.1 u.2|
  have hd : Continuous D := by
    unfold D defect
    fun_prop
  by_cases hn : (K ×ˢ F).Nonempty
  · obtain ⟨u,hu,hmin⟩ := (hk.prod hf).exists_isMinOn hn hd.continuousOn
    refine ⟨D u,?_,?_⟩
    · change 0 < |defect a u.1 u.2|
      apply abs_pos.mpr
      intro h
      have he : level a u.1 = u.2 := by
        apply (div_eq_iff (hp u.1.1).ne').mpr
        rw [mul_comm]
        exact sub_eq_zero.mp h
      apply hs _ hu.1
      rw [he]
      exact hu.2
    intro z hz E he
    change D u ≤ D (z,E)
    exact hmin (show (z,E) ∈ K ×ˢ F from ⟨hz,he⟩)
  exact ⟨1,zero_lt_one,fun z hz E he => (hn ⟨(z,E),hz,he⟩).elim⟩

theorem variable_gap (hl : Limit m σ a) (hk : IsCompact K) (hf : IsCompact F)
    (hs : ∀ z ∈ K, level a z ∉ F) :
    ∃ δ > 0, ∀ᶠ l in atTop, ∀ z ∈ K, ∀ E ∈ F, δ ≤ |defect (m (σ l)) z E| := by
  obtain ⟨c,hc,hmin⟩ := limit_gap hl.2.1.continuous hl.2.2.1 hk hf hs
  obtain ⟨b,hb⟩ := hf.exists_bound_of_continuousOn continuous_id.continuousOn
  have hp : 0 < |b| + 1 := by positivity
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hl.2.2.2 _ (hk.image continuous_fst) (c/2/(|b|+1)) (by positivity)]
    with l hm z hz E he
  have hx := hm _ (mem_image_of_mem Prod.fst hz)
  have hd : |m (σ l) z.1 - a z.1| < c/2/(|b|+1) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) hx
  have hE : |E| ≤ |b|+1 := by
    have hu : ‖E‖ ≤ b := hb _ he
    rw [Real.norm_eq_abs] at hu
    linarith [le_abs_self b]
  have hsub : |defect a z E - defect (m (σ l)) z E| ≤ c/2 := by
    rw [show defect a z E - defect (m (σ l)) z E = (m (σ l) z.1 - a z.1)*E
      by unfold defect; ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left hE (abs_nonneg _)).trans ((lt_div_iff₀ hp).mp hd).le
  have ht := abs_add_le (defect a z E - defect (m (σ l)) z E) (defect (m (σ l)) z E)
  rw [sub_add_cancel] at ht
  linarith only [hmin z hz E he,hsub,ht]

theorem window_gap {χ : ℝ → ℝ} (p : Program χ) (hl : Limit m σ a)
    {R b T : ℝ} (hR : 0 < R) (hb : 0 ≤ b) (hT : 0 ≤ T)
    {α : Pair → ℝ} (hk : HasCompactSupport α)
    (hs : ∀ z ∈ tsupport (window R b T - α), level a z ∉ tsupport p.η) :
    ∃ δ > 0, ∀ᶠ l in atTop, ∀ z ∈ tsupport (window R b T - α),
      ∀ E ∈ tsupport p.η, δ ≤ |defect (m (σ l)) z E| := by
  obtain ⟨_,hw⟩ := window_limited hR hb hT
  exact variable_gap hl (hw.pure.compact.sub hk).isCompact p.larger.compact.isCompact hs

#print axioms limit_gap
#print axioms variable_gap
#print axioms window_gap
end Helmholtz.WFA1
end
