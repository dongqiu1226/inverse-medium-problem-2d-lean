import AlignedB9
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Set Metric
open Helmholtz.Data
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Simple.Upper.Uniform
open scoped Real ContDiff
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {γ m : ℝ}
  {d : Collar hs γ} {s : Survey} {q : Observation} {F : Forward}

/-- The ray integral uses the continuous, pointwise representative. The
normal operator on the same contrast uses the L² representative. No
regularity of the comparison medium is needed. -/
def ContrastTests (s : Survey) (S : Set Medium) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ a ∈ S, ∀ b : Medium,
    let f := fun x => a.n x - b.n x
    (∀ᵐ u ∂incomingMeasure s.b, IntegrableOn
      (fun t => f (actualFlow s.b a u t).1 / a.n (actualFlow s.b a u t).1)
      (Icc 0 (actualExit s.b a u))) ∧
    MemLp (rayIntegral a (actualFlow s.b) (actualExit s.b) f) 2 (incomingMeasure s.b) ∧
    ∀ k : ℝ, 1 ≤ k →
      weakError a b ≤ min (C * raySize s.b a f)
        (D * (s.signal a b k + k^(-(1/2:ℝ))*energyError a b)) ∧
      ∀ g : Scalar, ContDiff ℝ ∞ g → tsupport g ⊆ ball (0:Plane) s.D →
        |s.response a b g| ≤ D*s.signal a b k*Real.sqrt (testRiesz g) +
          D*k⁻¹*uniformError a b*(∫ x, |g x|)

theorem GeometricSurvey.contrasts (h : GeometricSurvey d s q F m) :
    ContrastTests s S := by
  obtain ⟨C,hC,ray⟩ := h.transform
  obtain ⟨D,hD,test⟩ := h.tests
  refine ⟨C,D,hC,hD,?_⟩
  intro a ha b
  have hv := contrast_supported a b
  obtain ⟨hi,hl,hr⟩ := ray a ha (contrast a b) hv (fun x => a.n x - b.n x)
    (a.cont.sub b.cont).measurable (by
      filter_upwards [contrast_ae a b] with x hx
      exact hx.symm)
  refine ⟨hi,hl,?_⟩
  intro k hk
  obtain ⟨hw,hg⟩ := test a ha k hk (contrast a b) hv
  exact ⟨le_min hr hw,hg (uniformError a b) (norm_nonneg _) (contrast_uniform a b)⟩

theorem GeometricSurvey.phase_at_survey (h : GeometricSurvey d s q F m)
    (clip : NativeClippingAt (reference d) S F m) :
    NativeClippingAt s S F m := by
  have hb : s.b = (reference d).b := h.radius
  unfold NativeClippingAt timeGap times at clip ⊢
  rw [hb]
  exact clip

#print axioms GeometricSurvey.contrasts
#print axioms GeometricSurvey.phase_at_survey
end Helmholtz.Simple.Upper.Incoming.Boundary
end
