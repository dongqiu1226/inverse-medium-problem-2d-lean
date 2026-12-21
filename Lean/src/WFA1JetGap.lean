import WFA1SpectralGap

/-! Lemma 4.2. A single open neighbourhood of the bad symbol works
for all orders of the spectral expansion along the variable sequence.
No derivatives of the limiting coefficient enter the construction. -/
noncomputable section
open Set Filter Topology Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Selection
open Helmholtz.P1S4Exterior Helmholtz.P1S4Moving Helmholtz.P1S4Test
namespace Helmholtz.WFA1

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ}
    {K : Set Pair} {F : Set ℝ}

theorem thick_gap (hl : Limit m σ a) (hk : IsCompact K) (hf : IsCompact F)
    (hs : ∀ z ∈ K, level a z ∉ F) :
    ∃ r > 0, ∃ δ > 0, ∀ᶠ l in atTop, ∀ z ∈ cthickening r K,
      ∀ E ∈ F, δ ≤ |defect (m (σ l)) z E| := by
  have hc : Continuous (level a) := (continuous_snd.norm.pow 2).div
    (hl.2.1.continuous.comp continuous_fst) (fun z => (hl.2.2.1 _).ne')
  obtain ⟨r,hr,hsub⟩ := hk.exists_cthickening_subset_open
    (hf.isClosed.isOpen_compl.preimage hc) (fun z hz => hs z hz)
  exact ⟨r,hr,variable_gap hl (hk.cthickening (r:=r)) hf (fun _ hz => hsub hz)⟩

theorem energy_gap (hm : Smoothing m) (hl : Limit m σ a) (hk : IsCompact K)
    (hf : IsCompact F) (hs : ∀ z ∈ K, level a z ∉ F) :
    ∃ r > 0, ∃ δ > 0, ∀ᶠ l in atTop, ∀ z ∈ cthickening r K,
      ∀ E ∈ F, δ ≤ |level (m (σ l)) z - E| := by
  obtain ⟨r,hr,c,hc,hgap⟩ := thick_gap hl hk hf hs
  obtain ⟨b,B,hb,hB,hbound⟩ := hm.1
  refine ⟨r,hr,c/B,div_pos hc hB,?_⟩
  filter_upwards [hgap,hl.1.eventually hbound] with l hd hL z hz E he
  have hp := hb.trans_le (hL.2 z.1).1
  have h : defect (m (σ l)) z E =
      m (σ l) z.1 * (level (m (σ l)) z - E) := by
    unfold defect level
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
  have hu := hd z hz E he
  rw [h,abs_mul,abs_of_pos hp] at hu
  apply (div_le_iff₀ hB).mpr
  rw [mul_comm]
  exact hu.trans (mul_le_mul_of_nonneg_right (hL.2 _).2 (abs_nonneg _))

theorem jets_vanish {χ : ℝ → ℝ} (hm : Smoothing m) (hl : Limit m σ a)
    (hk : IsCompact K) (hf : HasCompactSupport χ)
    (hs : ∀ z ∈ K, level a z ∉ tsupport χ) :
    ∃ r > 0, ∃ δ > 0, ∀ᶠ l in atTop, ∀ z ∈ cthickening r K,
      ∀ E, |level (m (σ l)) z - E| < δ → ∀ j : ℕ, iteratedFDeriv ℝ j χ E = 0 := by
  obtain ⟨r,hr,c,hc,hsep⟩ := energy_gap hm hl hk hf.isCompact hs
  refine ⟨r,hr,c,hc,?_⟩
  filter_upwards [hsep] with l hd z hz E he j
  have hn : E ∉ tsupport χ := fun h => he.not_ge (hd z hz E h)
  have hzero : χ =ᶠ[𝓝 E] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

theorem vanishing_action {h : ℝ} (hh : 0 < h) {k : Pair → ℝ} {χ : ℝ → ℝ}
    (hs : ∀ z ∈ tsupport k, ∀ j : ℕ, iteratedFDeriv ℝ j χ (level a z) = 0)
    {b : Pair → ℝ}
    (hlocal : ∀ z, (∀ j : ℕ, iteratedFDeriv ℝ j k z = 0) ∨
      (∀ j : ℕ, iteratedFDeriv ℝ j χ (level a z) = 0) → b z = 0) :
    action h b = 0 := by
  have hb : b = 0 := by
    funext z
    apply hlocal
    by_cases hz : z ∈ tsupport k
    · exact Or.inr (hs z hz)
    left
    intro j
    have he : k =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  rw [hb,action_zero hh]

#print axioms thick_gap
#print axioms energy_gap
#print axioms jets_vanish
#print axioms vanishing_action
end Helmholtz.WFA1
end
