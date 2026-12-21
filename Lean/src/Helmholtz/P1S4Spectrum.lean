import Helmholtz.P1S4Multiplier

/-! Lemma 4.4, C. The Fourier multiplier representation
of the continuous functions on a compact spectral interval. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.P1S4Spectrum

abbrev Interval := Icc (0:ℝ) 1
abbrev Index := C(Plane,↑Interval)
abbrev Symbol := C(↑Interval,ℂ)

def Acts (j : Index) (f : Symbol) (T : Op) : Prop :=
  ∀ u : State, ∀ᵐ ξ ∂volume, (𝓕 (T u) : State) ξ = f (j ξ) * (𝓕 u : State) ξ

variable {j : Index} {f : Symbol} {T S : Op}

theorem exists_operator (j : Index) (f : Symbol) : ∃ T : Op, Acts j f T := by
  have hc : Continuous (fun x => f (j x)) := f.continuous.comp j.continuous
  obtain ⟨A,ha,_⟩ := multiplier (a:=fun x => (f (j x)).re) (Complex.continuous_re.comp hc).measurable (norm_nonneg f)
    (fun x => (Complex.abs_re_le_norm _).trans (f.norm_coe_le_norm _))
  obtain ⟨B,hb,_⟩ := multiplier (a:=fun x => (f (j x)).im) (Complex.continuous_im.comp hc).measurable (norm_nonneg f)
    (fun x => (Complex.abs_im_le_norm _).trans (f.norm_coe_le_norm _))
  let F := Lp.fourierTransformₗᵢ Plane ℂ
  let P := A + Complex.I • B
  let T : Op := F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L P ∘L
    F.toContinuousLinearEquiv.toContinuousLinearMap
  have he (u : State) : 𝓕 (T u) = P (𝓕 u) := F.apply_symm_apply _
  refine ⟨T,fun u => ?_⟩
  rw [he]
  let v : State := 𝓕 u
  change ∀ᵐ ξ ∂volume, (A v + Complex.I • B v) ξ = f (j ξ) * v ξ
  filter_upwards [Lp.coeFn_add (A v) (Complex.I • B v),Lp.coeFn_smul Complex.I (B v),
    ha v,hb v] with ξ h₁ h₂ h₃ h₄
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,h₄,smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im (f (j ξ))]
  ring

theorem Acts.unique (ht : Acts j f T) (hs : Acts j f S) : T = S := by
  ext u : 1
  apply (Lp.fourierTransformₗᵢ Plane ℂ).injective
  apply Lp.ext
  filter_upwards [ht u,hs u] with ξ h₁ h₂ using h₁.trans h₂.symm

def action (j : Index) (f : Symbol) := (exists_operator j f).choose

theorem acts (j : Index) (f : Symbol) : Acts j f (action j f) :=
  (exists_operator j f).choose_spec

#print axioms exists_operator
#print axioms Acts.unique
#print axioms acts
end Helmholtz.P1S4Spectrum
end
