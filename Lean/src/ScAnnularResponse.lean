import ScSumAnnulus

/-!
Paper 4.8, lines 1240–1244. The row of the annular
multiplier is a translated inverse Fourier transform.
No dependence on h is hidden in its Fourier normalization.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


/-- B candidate. Fourier inversion on compact smooth tests (2π convention). -/
def SmoothInversion : Prop :=
  ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    Integrable (inverseIntegral f) ∧ ∀ ξ, direct (inverseIntegral f) ξ = f ξ

def multiplierRow (f : Plane → ℂ) (x y : Plane) := inverseIntegral f (x-y)

variable {r R h : ℝ} {φ : Plane → ℝ} {f p q : Plane → ℂ}

theorem inverse_even (hf : ∀ ξ, f (-ξ) = f ξ) (x : Plane) :
    inverseIntegral f (-x) = inverseIntegral f x := by
  calc
    _ = incomingRow f x := (row_inverse_negative f x).symm
    _ = _ := by rw [incoming_reflected f x]; simp only [hf]

theorem multiplier_direct (inv : SmoothInversion) (hc : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hf : ∀ ξ, f (-ξ) = f ξ) (x : Plane) :
    Integrable (multiplierRow f x) ∧
      ∀ ξ, direct (multiplierRow f x) ξ = conj (posPhase x ξ)*f ξ := by
  have hr : multiplierRow f x = fun y ↦ inverseIntegral f (y+(-x)) := by
    funext y
    rw [multiplierRow,show x-y = -(y+ -x) by abel,inverse_even hf]
  rw [hr]
  obtain ⟨hi,hv⟩ := inv f hc hk
  refine ⟨translated_integrable hi (-x),?_⟩
  intro ξ
  rw [direct_translate,character_negative,hv]

def sumSupported (h r R : ℝ) (p q : Plane → ℂ) : Prop :=
  ∀ ξ η, p ξ ≠ 0 → q η ≠ 0 →
    r ≤ ‖scaled h (ξ+η)‖ ∧ ‖scaled h (ξ+η)‖ ≤ R

def shellSymbol (φ : Plane → ℝ) (h : ℝ) := complexSymbol φ ∘ scaled h

theorem shell_character (inv : SmoothInversion)
    (hh : 0 < h) (hr : 0 < r) (hφ : SumAnnulus r R φ)
    (x : Plane) :
    Integrable (multiplierRow (shellSymbol φ h) x) ∧
      ∀ ξ, direct (multiplierRow (shellSymbol φ h) x) ξ =
        conj (posPhase x ξ)*shellSymbol φ h ξ := by
  obtain ⟨hc,hk,_⟩ := annulus_data hr hφ
  apply multiplier_direct inv (hc.comp (show ContDiff ℝ ∞ (scaled h) by unfold scaled; fun_prop))
    (scaled_compact hk hh)
  intro ξ
  simp only [shellSymbol,Function.comp_apply,scaled,smul_neg,complexSymbol,hφ.evenness]


theorem reproduce_pair (inv : SmoothInversion)
    (hh : 0 < h) (hr : 0 < r) (hφ : SumAnnulus r R φ)
    (hp : Integrable p) (hq : Integrable q) (hs : sumSupported h r R p q)
    (x : Plane) :
    (∫ y, multiplierRow (shellSymbol φ h) x y * (incomingRow p y * incomingRow q y)) =
      incomingRow p x * incomingRow q x := by
  obtain ⟨hi,hd⟩ := shell_character inv hh hr hφ x
  have he := double_direct hp hq hi
  simp only [mul_assoc] at he
  rw [he]
  conv_rhs =>
    arg 2
    unfold incomingRow
  conv_rhs => rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  rw [← integral_const_mul,incomingRow,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hp' : p ξ = 0
  · simp [hp']
  by_cases hq' : q η = 0
  · simp [hq']
  obtain ⟨hl,hu⟩ := hs ξ η hp' hq'
  rw [add_comm η ξ,hd,character_add,map_mul]
  simp only [shellSymbol,Function.comp_apply,complexSymbol,hφ.one _ hl hu,Complex.ofReal_one]
  ring

#print axioms inverse_even
#print axioms multiplier_direct
#print axioms shell_character
#print axioms reproduce_pair

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
