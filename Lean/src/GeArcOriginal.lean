import GeArcMorse

/-!
Lemma 5.6, lines 1749–1757 and 1776–1845. Classification C.
Uniform bound on the actual one-dimensional stationary contribution
before the change of coordinates. The geometric construction of the
centered phase and reference comparison is a separate obligation.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

theorem centered_arc {R α β b M U r E : ℝ}
    (hF : FresnelLimit) (hR : 0 < R) (ha : 0 < α)
    (hb : 0 < b) (hu : b < R*Real.sqrt α) (hU : 1 ≤ U)
    (hE : 0 ≤ E) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ k ρ L s σ : ℝ, ρ ∈ Ioc (0:ℝ) U → L = k*ρ → 1 ≤ L →
      s = ρ*Real.sqrt L → |σ| = 1 →
      ∀ (p : Morse R α β) (ψ : Scalar) (F A : Trace) (B B' : ZAmp),
      Continuous ψ → Continuous B → Continuous (fun t ↦ (A t).v) →
      (∀ t ∈ zone R, ψ t = ψ 0 + σ*(p.φ t-p.φ 0)) →
      Whole R F → (fun t ↦ (F t).v) = p.h → Whole R A →
      Vanish A (p.inv (-b)) → Vanish A (p.inv b) →
      TraceBound R M F → TraceBound R M A → Corrector R M B B' →
      (1 ≤ s ∨ r ≤ ρ → Weighted R M ρ F ∧ Weighted R M ρ A) →
      (s < 1 → ρ < r → Reference R α β b M ρ F A) →
      ∀ e : ℂ, ‖e‖ ≤ E*(1/L^2 + 1/(k*L)) →
      |‖incident L k (p.inv (-b)) (p.inv b) ψ (fun t ↦ ((A t).v:ℂ)) B + e‖^2 -
        (2*Real.pi/L)*((A 0).v^2/p.h 0)| ≤ C*budget L s k := by
  have hc := chart_bounds_cost R α β M U
  obtain ⟨C,hc₀,h⟩ := physical_uniform hF hb hc.1 hE hU hr
  refine ⟨C,hc₀,?_⟩
  intro k ρ L s σ hρ hL hL₁ hs hσ p ψ F A B B' hψ hB hA₀ ht hf hp hA
    he he' h₁ h₂ h₃ hlarge hsmall e herr
  have hh : |σ*L| = L := by
    rw [abs_mul,hσ,one_mul,abs_of_pos (zero_lt_one.trans_le hL₁)]
  let P := p.amplitude ha hu hf hp hA he he'
  have h₄ (h₅ : 1 ≤ s ∨ r ≤ ρ) : Strong P (chartCost R α β M U) ρ := by
    obtain ⟨h₆,h₇⟩ := hlarge h₅
    exact (p.strong hR ha hb hu hρ.1 hρ.2 hf hp hA he he' h₆ h₇).mono hc.2.2.1
  have hg := h (σ*L) k (by rwa [hh]) ρ hρ (hh.trans hL) s
    (by rwa [hh]) P h₄
    (fun hs' hρ' ↦ p.reference hR ha hb hu hρ.1 hU hf hp hA he he' h₁ h₂
      (hsmall hs' hρ')) (p.pullB B) (p.pullB' F B B')
    (p.corrector ha hu hf hp h₃) (fun x hx ↦ by
      have hq := p.corrector_bounds ha hu hf hp h₁ h₃ x hx
      exact ⟨hq.1.trans hc.2.1,hq.2.trans hc.2.1⟩)
    (modulation L ψ 0) e (modulation_norm _ _ _) (by rwa [hh])
  have hv : P.f 0 ^ 2 = (A 0).v^2/p.h 0 := by
    have hz := ha.trans_le (p.pinched 0 ⟨neg_lt_zero.mpr hR,hR⟩).1
    rw [show P.f 0 = _ from p.amplitude_center hR ha hu hf hp hA he he',
      div_pow,Real.sq_sqrt hz.le]
  rw [hh,hv] at hg
  rw [p.push hR ha hb hu L k σ hψ hB hA₀ hf hp hA he he' h₃ ht]
  simpa only [measured,add_zero] using hg

#print axioms centered_arc
end Helmholtz.Simple.FiniteMorse.RealArc
end
