import Helmholtz.P1S4Common
import Helmholtz.P1S4Symbol

/-! Lemma 4.4, C. The actual frozen factors in the manuscript.
Time is normalized as s = 2πt. Thus ds/(2π)=dt. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.ShortSymbol
open Helmholtz.P1S4Regular Helmholtz.P1S4Circle Helmholtz.P1S4Radial
open scoped Real ContDiff
namespace Helmholtz.P1S4Wave

def osc (z ξ : Plane) : ℂ := Complex.exp (↑(inner ℝ z ξ) * Complex.I)

def factor (b : Symbol) (χ : ℝ → ℝ) (m : ℝ) (x z ξ : Plane) : ℂ :=
  osc z ξ * ↑(b x ξ * χ (‖ξ‖^2/m))

def scalar : ℂ := ↑(((2*π)^2:ℝ)⁻¹)

def lead (b : Symbol) (χ : ℝ → ℝ) (m : ℝ) (x z : Plane) (t : ℝ) :=
  scalar * wave m (factor b χ m x z) t

def inverse (a : Symbol) (x z : Plane) :=
  scalar * ∫ ζ, osc z ζ * ↑(a x ζ)

theorem osc_add (z ξ η : Plane) : osc z (ξ+η) = osc z ξ * osc z η := by
  rw [osc,osc,osc,inner_add_right,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem osc_norm (z ξ : Plane) : ‖osc z ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem osc_continuous : Continuous (Function.uncurry osc) := by
  unfold Function.uncurry osc
  fun_prop

variable {b d : Symbol} {χ : ℝ → ℝ} {l R c m n : ℝ} {x z ξ : Plane}

theorem factor_nonzero (h : factor b χ m x z ξ ≠ 0) : b x ξ ≠ 0 := by
  intro he
  exact h (by simp [factor,he])

theorem factor_smooth (hb : ContDiff ℝ ∞ (Function.uncurry b)) (hχ : ContDiff ℝ ∞ χ)
    (m : ℝ) (x z : Plane) : ContDiff ℝ ∞ (factor b χ m x z) := by
  have ho : ContDiff ℝ ∞ (osc z) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)).mul
      contDiff_const).cexp
  have hf : ContDiff ℝ ∞ (b x) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have he : ContDiff ℝ ∞ (fun ξ : Plane => ‖ξ‖^2/m) :=
    (contDiff_id.norm_sq ℝ).div_const m
  exact ho.mul (Complex.ofRealCLM.contDiff.comp (hf.mul (hχ.comp he)))

theorem support_radius (hb : HasCompactSupport (Function.uncurry b)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ξ, b x ξ ≠ 0 → ‖ξ‖ ≤ M := by
  obtain ⟨M,hM,hbound⟩ := hb.isCompact.isBounded.exists_pos_norm_le
  refine ⟨M,hM,?_⟩
  intro x ξ hξ
  have h := hbound (x,ξ) (subset_tsupport _ hξ)
  rw [Prod.norm_def] at h
  exact (le_max_right _ _).trans h

theorem pair (h : Cutoffs b d χ l R c) (m n : ℝ) (x z : Plane)
    (hu : ∃ ξ, b x ξ ≠ 0) (hv : ∃ η, d x η ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ Annular (factor b χ m x z) l M ∧
      Annular (factor d χ n x z) l M ∧
      Separated (factor b χ m x z) (factor d χ n x z) (l*c) := by
  obtain ⟨M,hM,hbound⟩ := support_radius h.dCompact
  obtain ⟨ξ,hξ⟩ := hu
  obtain ⟨η,hη⟩ := hv
  refine ⟨max R M,hM.trans_le (le_max_right _ _),
    ⟨h.lower,factor_smooth h.bSmooth h.χSmooth _ _ _,?_⟩,
    ⟨h.lower,factor_smooth h.dSmooth h.χSmooth _ _ _,?_⟩,?_⟩
  · intro α hα
    have ha := h.annuli _ _ _ (factor_nonzero hα) hη
    exact ⟨ha.1,ha.2.1.trans (le_max_left _ _)⟩
  · intro β hβ
    have ha := h.annuli _ _ _ hξ (factor_nonzero hβ)
    exact ⟨ha.2.2.1,(hbound _ _ (factor_nonzero hβ)).trans (le_max_right _ _)⟩
  · intro α β hα hβ
    obtain ⟨h₁,-,h₂,h₃⟩ := h.annuli _ _ _ (factor_nonzero hα) (factor_nonzero hβ)
    exact P1S4Coarea.avoid_zero h.lower h.angle h₁ h₂ h₃

theorem weight_identity (b d : Symbol) (χ : ℝ → ℝ) (m n : ℝ)
    (x z ζ : Plane) (θ : ℝ) :
    (n:ℂ)/2 * after (factor b χ m x z) (factor d χ n x z)
      (Real.sqrt (n/m)) (ζ,θ) =
      osc z ζ * ↑(amplitude b d χ m n x ζ θ) := by
  let ξ := param ζ (Real.sqrt (n/m)) θ
  have he : osc z ζ = osc z ξ * osc z (ζ-ξ) := by
    rw [← osc_add,add_sub_cancel]
  rw [he]
  simp only [after,factor,amplitude,weight,Complex.real_smul,ξ]
  push_cast
  ring

#print axioms osc_add
#print axioms osc_norm
#print axioms osc_continuous
#print axioms factor_nonzero
#print axioms factor_smooth
#print axioms support_radius
#print axioms pair
#print axioms weight_identity
end Helmholtz.P1S4Wave
end
