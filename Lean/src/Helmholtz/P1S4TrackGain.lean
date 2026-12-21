import Helmholtz.P1S4DiagonalTrack

/-! Lemma 4.4, C. From decay along every bounded track to
the uniform unrestricted kernel estimate. Only output points
in the fixed compact projection of the symbol are tested. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile
open scoped Real
namespace Helmholtz.P1S4Local

variable {m : ℝ → Plane → ℝ} {b : Symbol} {χ : ℝ → ℝ}

theorem from_tracks (hm : Smoothing m) (hb : Pure b) (H : Profile χ)
    (ht : ∀ R > (0:ℝ), ∀ D > (0:ℝ), ∀ ε > (0:ℝ),
      ∀ p : Track R D, decays m b χ ε p) : Gain m b (core m b χ) := by
  obtain ⟨B,hB⟩ := (hb.compact.isCompact.image continuous_fst).isBounded.subset_ball 0
  let D := max B 1
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨hf,⟨A,hA,ha⟩,_⟩ := core_freezing hm H hb
  intro R hR ε he N
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhdsWithin_iff.mp (simultaneous hR hD.le (ht R hR D hD ε he) N)
  refine ⟨max ((1+δ⁻¹)^N*A) ((1+δ)^N),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hf,ha] with h hh hu h₁ x y t hr hmiss
  have hh' : 0 < h := hh
  by_cases hx : x ∈ Prod.fst '' tsupport (Function.uncurry b)
  swap
  · rw [hu.2.support hu.1 hx,norm_zero,mul_zero]; positivity
  let L := distance x y (h*tau t)
  have hL : 0 ≤ L := distance_nonneg _ _ _
  by_cases hl : h < δ*L
  swap
  · have h₂ : L/h ≤ δ⁻¹ := by
      rw [div_le_iff₀ hh',inv_mul_eq_div,le_div_iff₀ hδ,mul_comm]
      exact not_lt.mp hl
    apply le_trans _ (le_max_left _ _)
    exact mul_le_mul (pow_le_pow_left₀ (weight_pos hh' _ _ _).le
      (add_le_add_right h₂ 1) N) (h₁ x y t) (norm_nonneg _) (by positivity)
  have hp : 0 < L := pos_of_mul_pos_right (hh'.trans hl) hδ.le
  have h₂ := hB hx
  rw [mem_ball,dist_zero_right] at h₂
  let p : Site R D := ⟨x,y,h*tau t,h₂.le.trans (le_max_left _ _),hp,hr⟩
  let e := h/L
  have h₃ : 0 < e := div_pos hh' hp
  have h₄ : e < δ := (div_lt_iff₀ hp).mpr hl
  have h₅ : p.h e = h := div_mul_cancel₀ _ hp.ne'
  have h₆ : p.time e = t := by
    rw [Site.time,h₅]
    change h*tau t/(2*π*h) = t
    unfold tau
    field_simp
  have h₇ : missed m b ε e p := by
    rw [missed,h₅]
    exact hmiss
  have h₈ := hs (show e ∈ ball 0 δ ∩ Ioi 0 from
    ⟨by simpa [mem_ball,abs_of_pos h₃] using h₄,h₃⟩) p h₇
  rw [measured,h₅,h₆] at h₈
  refine le_trans ?_ (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left h₈ (pow_nonneg (weight_pos hh' x y (h*tau t)).le N)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (weight_pos hh' _ _ _).le h₃.le) ?_ _
  change (1+L/h)*e ≤ 1+δ
  rw [add_mul,one_mul,show L/h*e = 1 by unfold e; field_simp]
  linarith

#print axioms from_tracks
end Helmholtz.P1S4Local
end
