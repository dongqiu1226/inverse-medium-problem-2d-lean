import GeWKBOperator

/-!
Lemma 5.2, line 1527. Classification A.
Axis jets for complex products and exponentials are derived through
the ordinary real derivatives, including the cross coefficient two.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {f g : ℝ → ℂ} {u v a b : ℂ}

theorem JetAtZero.add (hf : JetAtZero f u v) (hg : JetAtZero g a b) :
    JetAtZero (fun t ↦ f t+g t) (u+a) (v+b) := by
  have he : deriv (fun t ↦ f t+g t) =ᶠ[𝓝 0] fun t ↦ deriv f t + deriv g t := by
    filter_upwards [hf.1,hg.1] with t ht ht'
    exact (ht.hasDerivAt.add ht'.hasDerivAt).deriv
  refine ⟨?_,hf.2.1.add hg.2.1,(hf.2.2.add hg.2.2).congr_of_eventuallyEq he⟩
  filter_upwards [hf.1,hg.1] with t ht ht'
  exact ht.add ht'

theorem JetAtZero.mul (hf : JetAtZero f u v) (hg : JetAtZero g a b) :
    JetAtZero (fun t ↦ f t*g t) (u*g 0+f 0*a) (v*g 0+2*u*a+f 0*b) := by
  have he : deriv (fun t ↦ f t*g t) =ᶠ[𝓝 0]
      fun t ↦ deriv f t*g t + f t*deriv g t := by
    filter_upwards [hf.1,hg.1] with t ht ht'
    exact (ht.hasDerivAt.mul ht'.hasDerivAt).deriv
  have ht := (hf.2.2.mul hg.2.1).add (hf.2.1.mul hg.2.2)
  refine ⟨?_,hf.2.1.mul hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with t ht ht'
    exact ht.mul ht'
  · convert ht.congr_of_eventuallyEq he using 1
    rw [hf.2.1.deriv,hg.2.1.deriv]
    ring

theorem JetAtZero.mult (hf : JetAtZero f u v) (c : ℂ) :
    JetAtZero (fun t ↦ c*f t) (c*u) (c*v) := by
  have he : deriv (fun t ↦ c*f t) =ᶠ[𝓝 0] fun t ↦ c*deriv f t :=
    hf.1.mono (fun _ ht ↦ (ht.hasDerivAt.const_mul c).deriv)
  exact ⟨hf.1.mono (fun _ ht ↦ ht.const_mul _),hf.2.1.const_mul _,
    (hf.2.2.const_mul c).congr_of_eventuallyEq he⟩

theorem JetAtZero.addRight (hf : JetAtZero f u v) (c : ℂ) :
    JetAtZero (fun t ↦ f t+c) u v := by
  have he : deriv (fun t ↦ f t+c) =ᶠ[𝓝 0] deriv f :=
    hf.1.mono (fun _ ht ↦ (ht.hasDerivAt.add_const c).deriv)
  exact ⟨hf.1.mono (fun _ ht ↦ ht.add_const _),hf.2.1.add_const _,
    hf.2.2.congr_of_eventuallyEq he⟩

theorem JetAtZero.embed {p : ℝ → ℝ} {r s : ℝ} (hp : JetAtZero p r s) :
    JetAtZero (fun t ↦ (p t:ℂ)) (r:ℂ) (s:ℂ) := by
  have he : deriv (fun t ↦ (p t:ℂ)) =ᶠ[𝓝 0] fun t ↦ ((deriv p t : ℝ):ℂ) :=
    hp.1.mono (fun t ht ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv)
  exact ⟨hp.1.mono (fun t ht ↦
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).differentiableAt),
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hp.2.1,
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hp.2.2).congr_of_eventuallyEq he⟩

theorem JetAtZero.exp (hf : JetAtZero f u v) :
    JetAtZero (fun t ↦ Complex.exp (f t)) (Complex.exp (f 0)*u)
      (Complex.exp (f 0)*(u^2+v)) := by
  have he : deriv (fun t ↦ Complex.exp (f t)) =ᶠ[𝓝 0]
      fun t ↦ Complex.exp (f t)*deriv f t :=
    hf.1.mono (fun _ ht ↦ by simpa only [mul_comm] using ht.hasDerivAt.cexp.deriv)
  have hh := hf.2.1.cexp.mul hf.2.2
  refine ⟨hf.1.mono (fun _ ht ↦ ht.hasDerivAt.cexp.differentiableAt),
    by simpa only [mul_comm] using hf.2.1.cexp,?_⟩
  convert hh.congr_of_eventuallyEq he using 1
  rw [hf.2.1.deriv]
  ring

#print axioms JetAtZero.add
#print axioms JetAtZero.mul
#print axioms JetAtZero.mult
#print axioms JetAtZero.addRight
#print axioms JetAtZero.embed
#print axioms JetAtZero.exp
end Helmholtz.Paper.WKB
end
