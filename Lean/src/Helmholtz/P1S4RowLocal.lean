import Helmholtz.P1S4RowLip
import Helmholtz.P1S4Gap

/-! Lemma 4.2, C. Local support and the original Cutoff
definition imply the quantitative row hypotheses automatically. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory FourierTransform Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Mean Helmholtz.P1S4Reference
open scoped Real
namespace Helmholtz.P1S4Rows

variable {b : Kernel} {B : ℝ → Op} {p : Pair} {d : ℝ}

theorem compact_support (hl : ∀ᶠ h in 𝓝[>] (0:ℝ), Local b p d h) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ z, b h z ≠ 0 → ‖z.2‖ ≤ 2*π*R := by
  let R := (1+‖p.2‖+|d|)/(2*π)
  refine ⟨R,by unfold R; positivity,?_⟩
  filter_upwards [hl] with h hx z hz
  have h₁ := hx z (subset_tsupport _ hz)
  rw [Prod.dist_eq] at h₁
  have h₂ := dist_triangle z.2 p.2 0
  rw [dist_zero_right,dist_zero_right] at h₂
  unfold R
  rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
  linarith only [h₂,(le_max_right _ _).trans h₁,le_abs_self d]

theorem physical (hb : Cutoff b B)
    (hl : ∀ᶠ h in 𝓝[>] (0:ℝ), Local b p d h) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f : State, ⇑(B h f) =ᵐ[volume] series (b h) h f := by
  rcases hb.2.2 with h|h
  · filter_upwards [h.2] with k hk f
    exact (hk f).mono fun x hx => hx.2
  obtain ⟨R,hR,h₁⟩ := compact_support hl
  filter_upwards [h,h₁] with k hk h₂ f
  have hz (z : Pair) : b k z = 0 := by
    let ξ : Plane := PiLp.single 2 0 (2*π*R+1)
    have he : ‖ξ‖ = 2*π*R+1 := by
      unfold ξ
      rw [PiLp.norm_single,Real.norm_of_nonneg (by positivity)]
    rw [hk.1 z,← hk.1 (z.1,ξ)]
    by_contra hn
    have h₃ : ‖ξ‖ ≤ 2*π*R := h₂ (z.1,ξ) hn
    linarith
  filter_upwards [hk.2 f] with x hx
  rw [hx]
  simp only [series,value,hz,mul_zero,zero_mul,integral_zero]

theorem row_bounds (hb : Cutoff b B)
    (hl : ∀ᶠ h in 𝓝[>] (0:ℝ), Local b p d h) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Rows (B h) (C/h) (L/h^2) := by
  obtain ⟨R,hR,h₁⟩ := compact_support hl
  obtain ⟨C,hC,h₂⟩ := hb.2.1 0
  obtain ⟨D,_,h₃⟩ := hb.2.1 1
  obtain ⟨_,_,h₄⟩ := hb.1
  let A := max C D
  have ha : 0 < A := hC.trans_le (le_max_left _ _)
  have hu := unit_pos
  refine ⟨A*R*Real.sqrt unitArea,(2*π*R+1)*A*R*Real.sqrt unitArea,by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),h₁,h₂,h₃,h₄,physical hb hl]
    with h hh h₀ h₅ h₆ h₇ h₈ h₉
  have hbudget : Budget (b h) A R := by
    refine ⟨h₈.1,hR,ha,?_,?_,h₅⟩
    · intro z
      simpa only [norm_iteratedFDeriv_zero] using (h₆ z).trans (le_max_left C D)
    · intro z
      simpa only [norm_iteratedFDeriv_one] using (h₇ z).trans (le_max_right C D)
  exact hbudget.rows hh (show h < 1 from h₀).le h₉

#print axioms compact_support
#print axioms physical
#print axioms row_bounds
end Helmholtz.P1S4Rows
end
