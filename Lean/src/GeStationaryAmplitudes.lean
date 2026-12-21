import GeStationaryMeasured

/-!
Lemma 5.7, lines 1878–1885. Classification C.
The corrected product contains both linear i/k terms with opposite
signs and the quadratic term b_x b_z / k². No term is discarded.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

def mainAmplitude (F : Optics) (σ τ : Bool) (χ : ℝ → ℝ) (q : PairX) (t : ℝ) :=
  χ t * (F.amplitude σ q.1 t * F.amplitude τ q.2 t)

def lowerAmplitude (F : Optics) (σ τ : Bool) (χ : ℝ → ℝ) (k : ℝ) (q : PairX) (t : ℝ) : ℂ :=
  (χ t:ℂ) * (Complex.I *
    ((F.amplitude σ q.1 t:ℂ) * (F.next τ q.2 t:ℂ) -
     (F.next σ q.1 t:ℂ) * (F.amplitude τ q.2 t:ℂ)) +
    (k:ℂ)⁻¹ * ((F.next σ q.1 t:ℂ) * (F.next τ q.2 t:ℂ)))

def oscillatory (ν : Edge) (phase : ℝ → ℝ) (k : ℝ) (a : ℝ → ℝ) (b : ℝ → ℂ) :=
  ∫ t, wave (k*phase t) * ((a t:ℂ)+(k:ℂ)⁻¹*b t) ∂ν

theorem wave_conj (s : ℝ) : conj (wave s) = wave (-s) := by
  simp only [wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  congr 1
  ring

theorem wave_cancel (k s t : ℝ) :
    wave (k*s+π/4)*conj (wave (k*t+π/4)) = wave (k*(s-t)) := by
  rw [wave_conj,← wave_add]
  congr 1
  ring

theorem coefficient (a b c d : ℝ) {k : ℝ} (hk : 0 < k) :
    ((a:ℂ)+(b:ℂ)/(Complex.I*(k:ℂ))) *
      conj ((c:ℂ)+(d:ℂ)/(Complex.I*(k:ℂ))) =
      ((a*c:ℝ):ℂ)+(k:ℂ)⁻¹*
        (Complex.I*((a:ℂ)*d-(b:ℂ)*c)+(k:ℂ)⁻¹*((b:ℂ)*d)) := by
  have he : Complex.I⁻¹ = -Complex.I :=
    inv_eq_of_mul_eq_one_right (by rw [mul_neg,Complex.I_mul_I,neg_neg])
  simp only [map_add,map_inv₀,map_neg,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,
    div_eq_mul_inv,mul_inv_rev,inv_neg,he]
  linear_combination -((b:ℂ)*d*(k:ℂ)⁻¹^2) * Complex.I_sq

theorem field_integral {F : Optics} {R k : ℝ} {q : PairX}
    (hx : q.1 ∈ ball (0:Plane) R) (hz : q.2 ∈ ball (0:Plane) R)
    (ν : Edge) (σ τ : Bool) (χ : ℝ → ℝ) (hk : 0 < k) :
    localIntegral ν (F.field R k σ) (F.field R k τ) χ q =
      oscillatory ν (F.phase q) k (mainAmplitude F σ τ χ q) (lowerAmplitude F σ τ χ k q) := by
  apply integral_congr_ae
  filter_upwards with y
  simp only [link,Optics.field,if_pos hx,if_pos hz,wkb,map_mul,Optics.phase,
    mainAmplitude,lowerAmplitude,← wave_cancel,Complex.ofReal_mul]
  have hh := coefficient (F.amplitude σ q.1 y) (F.next σ q.1 y)
    (F.amplitude τ q.2 y) (F.next τ q.2 y) hk
  rw [Complex.ofReal_mul] at hh
  linear_combination (χ y:ℂ) * wave (k*F.travel q.1 y+π/4) *
    conj (wave (k*F.travel q.2 y+π/4)) * hh

#print axioms wave_conj
#print axioms wave_cancel
#print axioms coefficient
#print axioms field_integral
end Helmholtz.Paper.Stationary
end
