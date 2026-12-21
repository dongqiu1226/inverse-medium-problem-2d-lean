import Helmholtz.P1S4Domain
import Helmholtz.P1S4ResDiff
import Helmholtz.P1S4Diagonalize

/-! Lemma 4.4, C. For a constant reference coefficient the
resolvent parameter takes values in the unit interval. Its
Fourier formula is deduced from the previously identified graph. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Spectrum
open scoped InnerProduct Real
namespace Helmholtz.P1S4Resolvent

variable {a c C h : ℝ}

def ratio (a h : ℝ) (ξ : Plane) := a * symbol a h ξ

theorem ratio_mem (ha : 0 < a) (h : ℝ) (ξ : Plane) :
    ratio a h ξ ∈ P1S4Spectrum.Interval := by
  have he : 0 ≤ energy h ξ := by unfold energy; positivity
  rw [ratio,symbol,← div_eq_mul_inv]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right he)⟩

theorem ratio_cont (ha : 0 < a) (h : ℝ) : Continuous (ratio a h) := by
  unfold ratio symbol energy
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun _ => by positivity))

def index (ha : 0 < a) (h : ℝ) : Index :=
  ⟨fun ξ => ⟨ratio a h ξ,ratio_mem ha h ξ⟩,(ratio_cont ha h).subtype_mk _⟩

variable (N : Model (fun _ => a) h c C)

theorem Model.const_mass (u : State) : N.M u = (Real.sqrt a:ℂ) • u := by
  apply Lp.ext
  filter_upwards [N.mass u,Lp.coeFn_smul (Real.sqrt a:ℂ) u] with x hx hy
  rw [hx,hy,Pi.smul_apply,smul_eq_mul]

theorem Model.reference_eq (ha : 0 < a) (u : State) :
    ∀ᵐ ξ ∂volume, (𝓕 (N.reference u) : State) ξ =
      ((Real.sqrt a * symbol a h ξ:ℝ):ℂ) * (𝓕 u : State) ξ := by
  let w := N.reference u
  let d : ℂ := Real.sqrt a
  have he : Laplacian h w (N.M (u - N.M w)) := (N.laplace_iff _ _).mpr rfl
  unfold Laplacian at he
  rw [N.const_mass,N.const_mass,FourierTransform.fourier_smul,sub_eq_add_neg,FourierTransform.fourier_add,FourierTransform.fourier_neg,← sub_eq_add_neg,FourierTransform.fourier_smul] at he
  let U : State := 𝓕 u
  let W : State := 𝓕 w
  filter_upwards [he,Lp.coeFn_smul d (U-d • W),Lp.coeFn_sub U (d • W),
    Lp.coeFn_smul d W] with ξ h₁ h₂ h₃ h₄
  change (energy h ξ:ℂ)*W ξ = (d • (U-d • W)) ξ at h₁
  rw [h₂,Pi.smul_apply,h₃,Pi.sub_apply,h₄,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at h₁
  have hsq : d^2 = (a:ℂ) := by
    unfold d
    rw [← Complex.ofReal_pow,Real.sq_sqrt ha.le]
  have hn : ((a+energy h ξ:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show a+energy h ξ ≠ 0 by unfold energy; positivity)
  have h₅ : ((a+energy h ξ:ℝ):ℂ) * W ξ = d * U ξ := by
    rw [Complex.ofReal_add,add_mul,h₁,← hsq]
    ring
  change W ξ = ((Real.sqrt a * symbol a h ξ:ℝ):ℂ)*U ξ
  rw [Complex.ofReal_mul,symbol,Complex.ofReal_inv,mul_right_comm]
  change W ξ = d*U ξ * _
  rw [← h₅,mul_comm _ (((a+energy h ξ:ℝ):ℂ)⁻¹),inv_mul_cancel_left₀ hn]

theorem Model.constant_action (ha : 0 < a) : Acts (index ha h) coordinate N.J := by
  intro u
  change ∀ᵐ ξ ∂volume, (𝓕 (N.M (N.reference u)) : State) ξ = _
  rw [N.const_mass,FourierTransform.fourier_smul]
  filter_upwards [N.reference_eq ha u,Lp.coeFn_smul (Real.sqrt a:ℂ)
    (𝓕 (N.reference u) : State)] with ξ h₁ h₂
  rw [h₂,Pi.smul_apply,smul_eq_mul,h₁,← mul_assoc,← Complex.ofReal_mul,
    ← mul_assoc,← sq,Real.sq_sqrt ha.le]
  rfl

#print axioms ratio_mem
#print axioms ratio_cont
#print axioms Model.const_mass
#print axioms Model.reference_eq
#print axioms Model.constant_action
end Helmholtz.P1S4Resolvent
end
