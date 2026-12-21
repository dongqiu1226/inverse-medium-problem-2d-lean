import GeArcCube

/-!
Lemma 5.6, lines 1803–1804. Classification C.
Track both endpoint terms in the polynomial integral. The first one
cancels the finite-radius correction in the Fresnel limit.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M C a u v κ : ℝ}

def approximation (κ a v : ℝ) : ℂ :=
  leading κ * ((a:ℂ) + Complex.I * ((v/(2*κ) : ℝ) : ℂ))

theorem approximation_identity (hk : κ ≠ 0) (a v : ℝ) :
    rate κ * approximation κ a v =
    rate κ * (a:ℂ) * leading κ - (v/2:ℂ) * leading κ := by
  have hk' : (κ:ℂ) ≠ 0 := by exact_mod_cast hk
  unfold approximation rate
  push_cast
  field_simp
  ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

theorem Sextic.parts (p : Sextic) (hb : 0 < b) (κ : ℝ) :
    rate κ * (osc κ (-b) b p.f - (p.f 0 : ℂ)*fresnel κ (-b) b) =
      edge κ (-b) b p.d - osc κ (-b) b p.v ∧
    rate κ * (osc κ (-b) b p.v - (p.v 0 : ℂ)*fresnel κ (-b) b) =
      edge κ (-b) b p.r - osc κ (-b) b p.w := by
  have hh : -b ≤ b := by linarith
  have hs : Icc (-b) b ⊆ zone (b+1) := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hv : Continuous p.v := by unfold Sextic.v; fun_prop
  refine ⟨quadratic_parts hh hs κ ?_ hv.continuousOn
    (fun x _ ↦ p.deriv_d x) (fun x _ ↦ (p.decompose x).1),
    quadratic_parts hh hs κ hv.continuousOn ?_
    (fun x _ ↦ p.deriv_r x) (fun x _ ↦ (p.decompose x).2)⟩
  · exact fun x _ ↦ (p.deriv_f x).continuousAt.continuousWithinAt
  · unfold Sextic.w
    fun_prop

theorem Sextic.boundary (p : Sextic) (hb : 0 < b) (hp : p.f b = 0)
    (hm : p.f (-b) = 0) (κ : ℝ) :
    edge κ (-b) b p.d = -(p.f 0:ℂ) * (2 * rim κ b) := by
  have hd : p.d b = -(p.f 0)/b := by
    apply (eq_div_iff hb.ne').mpr
    linarith only [(p.decompose b).1,hp]
  have he : p.d (-b) = p.f 0/b := by
    apply (eq_div_iff hb.ne').mpr
    linarith only [(p.decompose (-b)).1,hm]
  have hh : quad κ (-b) = quad κ b := by simp [quad]
  rw [edge,hd,he,hh,rim]
  push_cast
  ring

theorem polynomial_error (hb : 0 < b) (a u v : ℝ) (hk : κ ≠ 0) :
    let p := jet b a u v
    let D := rate κ * (fresnel κ (-b) b - leading κ)
    rate κ ^ 2 * ((cap hb a u v).wave κ - approximation κ a v) =
      (a:ℂ) * (rate κ * (D - 2 * rim κ b)) -
      (v/2:ℂ)*D - edge κ (-b) b p.r + osc κ (-b) b p.w := by
  let p := jet b a u v
  obtain ⟨h₁,h₂⟩ := p.parts hb κ
  have he := p.boundary hb (jet_end hb a u v).1 (jet_end hb a u v).2.2.1 κ
  rw [he,(jet_center b a u v).1] at h₁
  rw [p.value,(jet_center b a u v).2.2,Complex.ofReal_div,Complex.ofReal_ofNat] at h₂
  have h₃ := approximation_identity hk a v
  dsimp only [Amp.wave,cap]
  linear_combination rate κ * h₁ - h₂ - rate κ * h₃

#print axioms approximation_identity
#print axioms Sextic.parts
#print axioms Sextic.boundary
#print axioms polynomial_error
end Helmholtz.Simple.FiniteMorse.RealArc
end
