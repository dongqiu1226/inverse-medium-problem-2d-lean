import Helmholtz.P1S4Excludes

/-! Lemma 4.4, C. The time and fractional radius are chosen
once, before the semiclassical parameter and any decay order. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Energy Helmholtz.P1S4Regular
namespace Helmholtz.P1S4Actual

variable {m n : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b d : Symbol} {l R c : ℝ}

theorem avoid (hm : Smoothing m) (hn : Smoothing n) (h : Cutoffs b d χ l R c) :
    ∃ τ ε : ℝ, 0 < τ ∧ 0 < ε ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t, |t| ≤ τ →
      0 < distance x y t → Miss (m h) b ε x y t ∨ Miss (n h) d ε x y (-t) := by
  obtain ⟨J,hJ⟩ := (h.dCompact.isCompact.image continuous_snd).isBounded.subset_ball (0:Plane)
  have hj (x η) (hy : d x η ≠ 0) : ‖η‖ ≤ max J 1 := by
    have hz := hJ ⟨(x,η),subset_tsupport (Function.uncurry d) hy,rfl⟩
    rw [mem_ball,dist_zero_right] at hz
    exact hz.le.trans (le_max_left _ _)
  obtain ⟨a,B,ha,hB,h₁⟩ := hm.1
  obtain ⟨e,F,he,hF,h₂⟩ := hn.1
  obtain ⟨P,hP,h₃⟩ := controlled hm h.radius
  obtain ⟨Q,hQ,h₄⟩ := controlled hn (show (0:ℝ) < max J 1 by positivity)
  let u := min a e
  let D := max B F
  let A := max P Q
  let M := 2*R/u
  let γ := (2*l/D)*c
  have hl := h.lower
  have hc := h.angle
  have hR := h.radius
  have hu : 0 < u := by unfold u; positivity
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := by unfold A; positivity
  have hM : 0 < M := by unfold M; positivity
  have hg : 0 < γ := by unfold γ; positivity
  let τ := min (1/A) (γ/(4*A))
  let ε := min (1/4:ℝ) (γ/(16*(2+M)))
  refine ⟨τ,ε,by unfold τ; positivity,by unfold ε; positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄] with h' ha' he' hp hq x y t ht hL
  have hm' : m h' x ∈ Icc u D :=
    ⟨(min_le_left _ _).trans (ha'.2 x).1,(ha'.2 x).2.trans (le_max_left _ _)⟩
  have hn' : n h' x ∈ Icc u D :=
    ⟨(min_le_right _ _).trans (he'.2 x).1,(he'.2 x).2.trans (le_max_right _ _)⟩
  have hp' : Controlled (m h') R A :=
    fun z hz w hw s => (hp z hz w hw s).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hq' : Controlled (n h') (max J 1) A :=
    fun z hz w hw s => (hq z hz w hw s).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  refine excludes h hu hm' hn' hp' hq' hj hL ?_ ?_ ?_ ?_
  · rw [mul_comm]
    exact (le_div_iff₀ hA).mp (ht.trans (min_le_left _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*A)).mp (ht.trans (min_le_right _ _))
  · linarith [show ε ≤ 1/4 from min_le_left _ _]
  have hv := (le_div_iff₀ (by positivity : 0 < 16*(2+M))).mp
    (show ε ≤ γ/(16*(2+M)) from min_le_right _ _)
  change 8 * (2+M) * ε < γ
  linarith

#print axioms avoid
end Helmholtz.P1S4Actual
end
