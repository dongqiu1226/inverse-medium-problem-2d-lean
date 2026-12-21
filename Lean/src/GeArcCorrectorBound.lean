import GeArcCorrector

/-!
Lemma 5.6, lines 1792–1793. Classification C.
A common numerical bound for the two complex amplitudes used by
physical_uniform. This bound does not depend on any selected scale.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R α β b M x : ℝ} {F : Trace} {B B' : ZAmp}

def correctorCost (α M : ℝ) :=
  speedCost α M*M + 2*speedCost α M*speedCost α M*M

theorem Morse.corrector_bounds (p : Morse R α β) (ha : 0 < α) (hb : b < R*Real.sqrt α)
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h) (h₁ : TraceBound R M F)
    (hc : Corrector R M B B') (x : ℝ) (hx : x ∈ sym b) :
    ‖p.pullB B x‖ ≤ correctorCost α M ∧ ‖p.pullB' F B B' x‖ ≤ correctorCost α M := by
  have hv := window_inside hb hx
  have ht := (p.at_inv ha hv).1
  obtain ⟨hu,hw⟩ := p.jacSize ha hv hf hp h₁
  obtain ⟨hB,hB'⟩ := hc.2.2 _ ht
  have hm := (norm_nonneg _).trans hB
  have hs : 0 ≤ speedCost α M := (abs_nonneg _).trans hu
  constructor
  · rw [Morse.pullB,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hu hB (norm_nonneg _) hs).trans
      (le_add_of_nonneg_right (by positivity))
  unfold Morse.pullB'
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have h₂ := mul_le_mul (mul_le_mul hw hu (abs_nonneg _) hs) hB
    (norm_nonneg _) (by positivity)
  have h₃ := mul_le_mul hu (mul_le_mul hu hB' (norm_nonneg _) hs) (by positivity) hs
  refine (add_le_add h₂ h₃).trans ?_
  unfold correctorCost
  nlinarith only [mul_nonneg hs hm]

theorem Morse.push (p : Morse R α β) (hR : 0 < R) (ha : 0 < α)
    (hb : 0 < b) (hu : b < R*Real.sqrt α) (L k σ : ℝ)
    {ψ : Scalar} (hψ : Continuous ψ) (hB : Continuous B)
    {A : Trace} (hA₀ : Continuous (fun x ↦ (A x).v))
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h) (hA : Whole R A)
    (he : Vanish A (p.inv (-b))) (he' : Vanish A (p.inv b))
    (hc : Corrector R M B B')
    (ht : ∀ t ∈ zone R, ψ t = ψ 0 + σ*(p.φ t-p.φ 0)) :
    incident L k (p.inv (-b)) (p.inv b) ψ (fun t ↦ ((A t).v:ℂ)) B =
      measured (σ*L) k (p.amplitude ha hu hf hp hA he he') (p.pullB B)
        (modulation L ψ 0) 0 := by
  have hz (x : ℝ) (hx : x ∈ sym b) : ψ (p.inv x) = ψ (p.inv 0) + σ*x^2/2 := by
    have hw := window_inside hu hx
    rw [ht _ (p.at_inv ha hw).1,p.origin hR ha,p.phase ha hw]
    ring
  have hw (x : ℝ) (_hx : x ∈ sym b) :
      ((p.amplitude ha hu hf hp hA he he').f x:ℂ) = (p.jac x:ℂ)*((A (p.inv x)).v:ℂ) := by
    rw [p.amplitude_value,Complex.ofReal_mul]
  have hh := incident_push hb (p.inverse_first ha hu) L k σ hψ
    (Complex.continuous_ofReal.comp hA₀) hB hz
    (p.corrector ha hu hf hp hc) hw (fun _ _ ↦ rfl)
  rw [p.origin hR ha] at hh
  exact hh

#print axioms Morse.corrector_bounds
#print axioms Morse.push
end Helmholtz.Simple.FiniteMorse.RealArc
end
