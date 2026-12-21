import PhaseObservation

/-!
Lemma 5.2. Classification C. Exact one-dimensional radial and angular
product rules on any nonsingular polar neighborhood. Components are real
and differentiable only near the evaluation point. No PDE identity is
part of the assumptions.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalWKB
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def Jet (f : ℝ → ℝ) (s : ℝ) : Prop :=
  (∀ᶠ t in 𝓝 s, DifferentiableAt ℝ f t) ∧ DifferentiableAt ℝ (deriv f) s

def combine (q : ℂ) (a b : ℝ) := (a:ℂ)+q*(b:ℂ)
def carrier (k t : ℝ) := PhaseLift.wave (k*t)
def freq (k : ℝ) : ℂ := Complex.I * (k:ℂ)

theorem carrier_deriv (k t : ℝ) :
    HasDerivAt (carrier k) (carrier k t * freq k) t := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).const_mul k)
  have hb := (ha.mul_const Complex.I).cexp
  refine hb.congr_deriv ?_
  simp [carrier,PhaseLift.wave,freq]
  ring

theorem carrier_norm (k t : ℝ) : ‖carrier k t‖ = 1 := PhaseLift.wave_norm _

theorem combined_deriv {a b : ℝ → ℝ} {t : ℝ} (q : ℂ)
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t) :
    HasDerivAt (fun s => combine q (a s) (b s))
      (combine q (deriv a t) (deriv b t)) t := by
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ha.hasDerivAt
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hb.hasDerivAt
  exact h₁.add (h₂.const_mul q)

def pack (E : ℝ → ℂ) (q : ℂ) (a b : ℝ → ℝ) (t : ℝ) :=
  E t * combine q (a t) (b t)

theorem pack_deriv {E : ℝ → ℂ} {c : ℂ} (he : ∀ t, HasDerivAt E (E t*c) t)
    (q : ℂ) {a b : ℝ → ℝ} {t : ℝ} (ha : DifferentiableAt ℝ a t)
    (hb : DifferentiableAt ℝ b t) :
    HasDerivAt (pack E q a b)
      (E t * (c * combine q (a t) (b t) + combine q (deriv a t) (deriv b t))) t := by
  refine ((he t).mul (combined_deriv q ha hb)).congr_deriv ?_
  ring

theorem pack_jet {E : ℝ → ℂ} {c : ℂ} (he : ∀ t, HasDerivAt E (E t*c) t)
    (q : ℂ) {a b : ℝ → ℝ} {t : ℝ} (ha : Jet a t) (hb : Jet b t) :
    deriv (pack E q a b) t =
      E t * (c * combine q (a t) (b t) + combine q (deriv a t) (deriv b t)) ∧
    deriv (deriv (pack E q a b)) t =
      E t * (c^2 * combine q (a t) (b t) +
        2*c * combine q (deriv a t) (deriv b t) +
        combine q (deriv (deriv a) t) (deriv (deriv b) t)) := by
  have heq : deriv (pack E q a b) =ᶠ[𝓝 t] fun s =>
      E s * (c * combine q (a s) (b s) + combine q (deriv a s) (deriv b s)) := by
    filter_upwards [ha.1,hb.1] with s hs hs'
    exact (pack_deriv he q hs hs').deriv
  refine ⟨heq.self_of_nhds,?_⟩
  rw [heq.deriv_eq]
  have h₁ := combined_deriv q ha.1.self_of_nhds hb.1.self_of_nhds
  have h₂ := combined_deriv q ha.2 hb.2
  refine (((he t).mul ((h₁.const_mul c).add h₂)).congr_deriv ?_).deriv
  simp only [Pi.add_apply]
  ring

#print axioms carrier_deriv
#print axioms carrier_norm
#print axioms combined_deriv
#print axioms pack_deriv
#print axioms pack_jet
end Helmholtz.Simple.OpticalWKB
end
