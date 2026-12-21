import Helmholtz.P1S4Scale

/-! Lemma 4.4, C. For a separated pair of annuli at least one
frozen phase has its full gradient uniformly separated from zero
on the entire active support of its factor. -/
noncomputable section
open Set Helmholtz.Data Helmholtz.P1S4Regular
open scoped Real
namespace Helmholtz.P1S4Phase

variable {b d : ShortSymbol.Symbol} {χ : ℝ → ℝ}
    {l R c u D m n a ε : ℝ} {x z : Plane} {t : ℝ}

def far (b : ShortSymbol.Symbol) (m a : ℝ) (x z : Plane) (t : ℝ) :=
  ∀ ξ, b x ξ ≠ 0 → a ≤ ‖velocity (params m x z t).1.1 (params m x z t).1.2 ξ‖^2

theorem velocity_pair (h : Cutoffs b d χ l R c)
    (hu : 0 < u) (hm : m ∈ Icc u D) (hn : n ∈ Icc u D)
    {ξ η : Plane} (hb : b x ξ ≠ 0) (hd : d x η ≠ 0) :
    ‖(2/m) • ξ‖ ≤ 2*R/u ∧ (2*l/D)*c ≤ ‖(2/m) • ξ + (2/n) • η‖ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.annuli _ _ _ hb hd
  have hl := h.lower
  have hR := h.radius
  have hD := (hu.trans_le hm.1).trans_le hm.2
  have hξ := h.lower.trans_le h₁
  have hη := h.lower.trans_le h₃
  have hmp := hu.trans_le hm.1
  have hnp := hu.trans_le hn.1
  have hnorm (v : Plane) (r : ℝ) (hr : 0 < r) :
      ‖(2/r) • v‖ = 2*‖v‖/r := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    ring
  have hdir (v : Plane) (r : ℝ) (hv : 0 < ‖v‖) (hr : 0 < r) :
      P1S4Coarea.dir ((2/r) • v) = P1S4Coarea.dir v := by
    rw [P1S4Coarea.dir,hnorm v r hr,smul_smul,P1S4Coarea.dir]
    congr 1
    field_simp
  constructor
  · rw [hnorm _ _ hmp]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left h₂ (by positivity)) hu hm.1
  · apply P1S4Coarea.avoid_zero (by positivity) h.angle
    · rw [hnorm _ _ hmp]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₁ (by positivity)) hmp hm.2
    · rw [hnorm _ _ hnp]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (by positivity)) hnp hn.2
    · rw [hdir ξ m hξ hmp,hdir η n hη hnp]
      exact h₄

theorem miss (he : 0 < ε) (hl : 2 ≤ size t z) (h : ¬far b m ((ε/2)^2) x z t) :
    ∃ ξ, b x ξ ≠ 0 ∧
      ‖z - (2*π*t) • ((2/m) • ξ)‖ ≤ ε * (|2*π*t| + ‖z‖) := by
  unfold far at h
  push Not at h
  obtain ⟨ξ,hξ,hsmall⟩ := h
  refine ⟨ξ,hξ,?_⟩
  have hsmall' := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsmall
  rw [gradient_scale,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (size_pos t z)).le,
    inv_mul_lt_iff₀ (size_pos t z)] at hsmall'
  have hp : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have ht : ‖t‖ ≤ |2*π*t| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) hp
  have hL : size t z ≤ 2 * (|2*π*t| + ‖z‖) := by
    unfold size at *
    linarith
  exact hsmall'.le.trans (by nlinarith only [mul_le_mul_of_nonneg_left hL he.le])

theorem separates (h : Cutoffs b d χ l R c) (hu : 0 < u) (hD : 0 < D) :
    ∃ a : ℝ, 0 < a ∧ ∀ m ∈ Icc u D, ∀ n ∈ Icc u D, ∀ x z t, 2 ≤ size t z →
      far b m a x z t ∨ far d n a x z (-t) := by
  let γ := (2*l/D)*c
  let M := 2*R/u
  have hl := h.lower
  have hc := h.angle
  have hR := h.radius
  have hg : 0 < γ := by unfold γ; positivity
  have hm : 0 < M := by unfold M; positivity
  let ε := min (1/4:ℝ) (γ / (16*(2+M)))
  have he : 0 < ε := by unfold ε; positivity
  have hs : 2*ε ≤ 1 := by linarith [show ε ≤ 1/4 from min_le_left _ _]
  have ht : 8*(2+M)*ε < γ := by
    have hv := (le_div_iff₀ (by positivity : 0 < 16*(2+M))).mp
      (show ε ≤ γ/(16*(2+M)) from min_le_right _ _)
    linarith
  refine ⟨(ε/2)^2,by positivity,?_⟩
  intro m h₁ n h₂ x z t hL
  by_contra! hbad
  obtain ⟨ξ,hξ,hx⟩ := miss he hL hbad.1
  obtain ⟨η,hη,hy⟩ := miss he (show 2 ≤ size (-t) z by rwa [size_neg]) hbad.2
  rw [mul_neg,abs_neg,neg_smul,sub_neg_eq_add] at hy
  obtain ⟨hx',hy'⟩ := velocity_pair h hu h₁ h₂ hξ hη
  have hp : 0 < |2*π*t| + ‖z‖ := by
    have hn : 0 < ‖t‖ + ‖z‖ := by unfold size at hL; linarith
    have hv : ‖t‖ ≤ |2*π*t| := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
    exact hn.trans_le (add_le_add_left hv _)
  exact ShortSymbol.reach_incompatible (x := z) (y := 0) (A := 0)
    (t := 2*π*t) (by simpa using hp) hg hx' hy' (by simp) (by simpa using hg.le) hs ht
    (by simpa using hx) (by simpa using hy)

#print axioms velocity_pair
#print axioms miss
#print axioms separates
end Helmholtz.P1S4Phase
end
