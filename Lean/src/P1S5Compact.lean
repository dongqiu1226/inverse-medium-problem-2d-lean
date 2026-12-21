import P1S5Remainder

/-!
Class C. Lemma 5.5, source/main.tex 1635–1665.
The compact estimate with an explicit remainder constant. The hypotheses
list ray geometry and pointwise derivative bounds, and no estimate of J.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel MeasureTheory Set Metric
set_option maxHeartbeats 1400000

def PolarData (n : Medium) (b : ℝ) (u : Rays) (τ : ExitTimes) (C R : ℝ) : Prop :=
  ∃ (Q : Entry) (P : Center) (j : Kernel) (T : ℝ),
    PullbackNull b Q ∧ Through n τ Q P ∧ Santalo n b u τ Q ∧
    PolarLaw n u τ Q P j ∧ Measurable (Function.uncurry j) ∧
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x) ∧
    (∀ᵐ x ∂area, ∀ᵐ θ ∂circle, τ n (Q x θ) ≤ T) ∧ Localized C R (residual n j)

theorem compact_uniform {S : Set Medium} {b : ℝ} {u : Rays} {τ : ExitTimes}
    {J : Medium → Contrast → InData b} (hrep : RayRepresentation S b u τ J)
    {c U B : ℝ} (hc : 0 < c) (hu : c < U) (hb : 1 ≤ B)
    (hn : ∀ n ∈ S, Helmholtz.P1S5Symbol.Regular c U B n)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hp : ∀ n ∈ S, PolarData n b u τ C R) :
    ∃ L E : ℝ, 0 < L ∧ 0 < E ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
      ∃ w : Contrast, ∃ A : ℝ,
      (∀ᵐ x ∂(volume : Measure Plane), w x = (Real.sqrt (Real.sqrt (n.n x)))⁻¹ * v x) ∧
      negativeHalf v ≤ L * negativeHalf w ∧
      ‖J n v‖^2 = 2 * (∫ ξ, riesz w ξ) + A ∧ |A| ≤ E * ‖down v‖^2 := by
  obtain ⟨L,hL,h⟩ := Helmholtz.P1S5Symbol.uniform_multiplier hc hu hb
  have hm : 0 < M (cover C R) :=
    add_pos_of_pos_of_nonneg one_pos (integral_nonneg (cover_nonneg hC hR))
  refine ⟨L,4*M (cover C R),hL,by positivity,?_⟩
  intro n hn' v hv
  obtain ⟨Q,P,j,T,hq,ht,hs,hl,hj,hy,hT,he⟩ := hp n hn'
  have hnm : ∀ y ∈ D, (n.n y)⁻¹ ≤ c⁻¹ :=
    fun y _ => one_div_le_one_div_of_le hc ((hn n hn').2.1 y).1 |>
      (fun t => by simpa only [one_div] using t)
  obtain ⟨w,A,hw,hA,hr⟩ := compact_decomposition hn' hrep hq ht hs hl hj hy
    (inv_pos.mpr hc).le hnm hT he hv
  exact ⟨w,A,hw,h n (hn n hn') v w hv hw,hA,hr⟩

theorem compact_ray {S : Set Medium} {b : ℝ} {u : Rays} {τ : ExitTimes}
    {J : Medium → Contrast → InData b} (hrep : RayRepresentation S b u τ J)
    {c U B : ℝ} (hc : 0 < c) (hu : c < U) (hb : 1 ≤ B)
    (hn : ∀ n ∈ S, Helmholtz.P1S5Symbol.Regular c U B n)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hp : ∀ n ∈ S, PolarData n b u τ C R) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
      negativeHalf v ^ 2 ≤ K * (‖J n v‖^2 + ‖down v‖^2) := by
  obtain ⟨L,E,hL,hE,h⟩ := compact_uniform hrep hc hu hb hn hC hR hp
  refine ⟨(L^2+1)*(E+1),by positivity,?_⟩
  intro n hn' v hv
  obtain ⟨w,A,hw,h₁,h₂,h₃⟩ := h n hn' v hv
  exact compact_estimate hL.le hE.le (weighted_riesz_integrable hv hw) h₁ h₂ h₃

#print axioms compact_uniform
#print axioms compact_ray
end Helmholtz.Interfaces.RayForms
end
