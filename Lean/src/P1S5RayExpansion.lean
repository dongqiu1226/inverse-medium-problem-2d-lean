import P1S5Family
import Helmholtz.P1S5PolarFamily

/-!
Class C. Lemma 5.5, source/main.tex 1635–1665.
Recover the actual localized remainder from polar expansions of the
optical Jacobi field and of the product of metric weights.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Polar Helmholtz.P1S5Symbol
open Helmholtz.Interfaces.RayCompactness MeasureTheory Set Metric
set_option maxHeartbeats 1300000

def Expansion (n : Medium) (j : Kernel) (s c B : ℝ) : Prop :=
  ∃ g : Coeffs, g.OnDisk s c B ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
    j x y = radius (x,y) * g.D (coords (x,y)) * g.J (coords (x,y)) ∧
    (fourth n x)⁻¹ * (fourth n y)⁻¹ = g.W (coords (x,y))

theorem localized_expansion {s c : ℝ} (hs : 1 < s) (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, Expansion n j s c B →
      Localized C (2*s) (residual n j) := by
  obtain ⟨C,hC,hu⟩ := expansion_regular hs hc B
  refine ⟨C,hC,?_⟩
  rintro n j ⟨g,hg,he⟩
  refine ⟨_,hu _ hg,?_⟩
  intro x hx y hy hxy
  have hx' : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
  have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
  have ht := hg (x,y) hxy (hx'.trans hs.le) (hy'.trans hs.le)
  have hm := Coeffs.cancel ht hc (radius_pos (p:=(x,y)) hxy).ne'
  obtain ⟨hj,hw⟩ := he x hx y hy hxy
  change radius (x,y) * g.localized hs (coords (x,y)) = _
  rw [Coeffs.localized,window_one hs (p:=(x,y)) hxy hx' hy',one_mul,
    residual,normal,principal,hj,mul_assoc 2 _ (fourth n y)⁻¹,hw,norm_sub_rev]
  exact hm.symm

def ExpandedData (n : Medium) (b : ℝ) (u : Rays) (τ : ExitTimes) (s c B : ℝ) : Prop :=
  ∃ (Q : Entry) (P : Center) (j : Kernel) (T : ℝ),
    PullbackNull b Q ∧ Through n τ Q P ∧ Santalo n b u τ Q ∧
    PolarLaw n u τ Q P j ∧ Measurable (Function.uncurry j) ∧
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x) ∧
    (∀ᵐ x ∂area, ∀ᵐ θ ∂circle, τ n (Q x θ) ≤ T) ∧ Expansion n j s c B

theorem expanded_polar_data {s c : ℝ} (hs : 1 < s) (hc : 0 < c) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n b u τ, ExpandedData n b u τ s c B → PolarData n b u τ C (2*s) := by
  obtain ⟨C,hC,hl⟩ := localized_expansion hs hc B
  refine ⟨C,hC,?_⟩
  rintro n b u τ ⟨Q,P,j,T,hq,ht,hs',hp,hm,hy,hT,he⟩
  exact ⟨Q,P,j,T,hq,ht,hs',hp,hm,hy,hT,hl n j he⟩

theorem expanded_compact_ray {S : Set Medium} (hne : S.Nonempty) (hs : SimpleFamily S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {s c B : ℝ} (hr : 1 < s) (hc : 0 < c)
    (hp : ∀ n ∈ S, ExpandedData n b u τ s c B) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
      negativeHalf v ^ 2 ≤ K * (‖J n v‖^2 + ‖down v‖^2) := by
  obtain ⟨C,hC,hu⟩ := expanded_polar_data hr hc B
  exact simple_compact_ray hne hs hrep hC (by linarith : 0 ≤ 2*s) (fun n hn => hu _ _ _ _ (hp n hn))

#print axioms localized_expansion
#print axioms expanded_polar_data
#print axioms expanded_compact_ray
end Helmholtz.Interfaces.RayForms
end
