import HourDWindow

/-!
For the single outgoing resolvent in §4.7 the energy cutoff is
removed before comparing with the source resolvent. On its complement
we invert algebraically in the spectral graph. No semiclassical
propagation or resolvent estimate is needed off the energy surface.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Coordinates μ} {p : Ω → ℝ} {χ «ω» : ℝ → ℝ}
    {δ Λ h E T A B : ℝ} {P Q H X : Op} {U : ℝ → Op} {m : Plane → ℝ}

def offSymbol (χ : ℝ → ℝ) (E s : ℝ) : ℂ := ((1-χ s)/(s-E):ℝ)

theorem off_graph (onto : Function.Surjective Φ) (hp : Measurable p)
    (hH : Mult Φ (fun ξ => (χ (p ξ):ℂ)) H) (hc : Measurable χ)
    (ha : 0 ≤ A) (hb : ∀ s, |χ s| ≤ A)
    (hd : 0 < δ) (hχ : ∀ s, |s-E| < δ → χ s = 1) :
    ∃ R : Op, ‖R‖ ≤ (1+A)/δ ∧ ∀ f,
      spectralGraph Φ p (R f) (f-H f+(E:ℂ) • R f) := by
  have hm : Measurable (fun ξ => offSymbol χ E (p ξ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_const.sub (hc.comp hp)).div (hp.sub measurable_const))
  have h₁ (s : ℝ) : ‖offSymbol χ E s‖ ≤ (1+A)/δ := by
    by_cases h : |s-E| < δ
    · rw [offSymbol,hχ s h,sub_self,zero_div,Complex.ofReal_zero,norm_zero]
      positivity
    rw [offSymbol,Complex.norm_real,Real.norm_eq_abs,abs_div]
    exact div_le_div₀ (by positivity) (by
      simpa using (abs_sub 1 (χ s)).trans (add_le_add le_rfl (hb s))) hd (le_of_not_gt h)
  have h₂ (s : ℝ) : 1-(χ s:ℂ)+(E:ℂ)*offSymbol χ E s = (s:ℂ)*offSymbol χ E s := by
    by_cases he : s = E
    · subst s
      simp [offSymbol,hχ E (by simpa using hd)]
    have hh := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr he)
    rw [Complex.ofReal_sub] at hh
    unfold offSymbol
    push_cast
    field_simp
    ring
  obtain ⟨R,hr,hR⟩ := spectral_multiplier Φ onto hm
    (show 0 ≤ (1+A)/δ by positivity) (fun ξ => h₁ (p ξ))
  refine ⟨R,hr,?_⟩
  intro f
  unfold spectralGraph
  rw [map_add,map_sub,map_smul]
  filter_upwards [hR f,hH f,Lp.coeFn_sub (Φ f) (Φ (H f)),
    Lp.coeFn_smul (E:ℂ) (Φ (R f)),
    Lp.coeFn_add (Φ f-Φ (H f)) ((E:ℂ) • Φ (R f))] with ξ h₁ h₂' h₃ h₄ h₅
  rw [h₅,Pi.add_apply,h₃,Pi.sub_apply,h₄,Pi.smul_apply,smul_eq_mul,h₁,h₂']
  linear_combination Φ f ξ * h₂ (p ξ)

def remainderSource (w : Weights m) (U : ℝ → Op) (H : Op) («ω» : ℝ → ℝ)
    (h E T : ℝ) (f : Signal) := w.T (cutoffSource U h E T «ω» (H (w.B f)))

def halfSolution (w : Weights m) (U : ℝ → Op) (H : Op) («ω» : ℝ → ℝ)
    (h E T : ℝ) (f : Signal) := w.B (halfResolvent U h E T «ω» (H (w.B f)))

theorem corrected_graph (w : Weights m) (hn : ∀ x, 0 < m x)
    (hB : ‖w.B‖ ≤ B) (onto : Function.Surjective Φ) (hp : Measurable p)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (mask : Mult Φ (energyMask p Λ) P) (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hH : Mult Φ (fun ξ => (χ (p ξ):ℂ)) H) (hc : Measurable χ)
    (ha : 0 ≤ A) (hb : ∀ s, |χ s| ≤ A) (hs : ∀ s, Λ < |s| → χ s = 0)
    (hd : 0 < δ) (hχ : ∀ s, |s-E| < δ → χ s = 1)
    (hw : ContDiff ℝ 1 «ω») (h0 : «ω» 0 = 1) (ht : «ω» T = 0) (f : Signal) :
    ∃ v : Signal, ‖v‖ ≤ B*((1+A)/δ)*B*‖f‖ ∧
      stationary m h (E:ℂ) (halfSolution w U H «ω» h E T f + v)
        (f+remainderSource w U H «ω» h E T f) := by
  obtain ⟨R,hR,hr⟩ := off_graph onto hp hH hc ha hb hd hχ
  have hband := window_band hH (fun ξ ht => by rw [hs _ ht,Complex.ofReal_zero]) (w.B f)
  have hj := truncated_graph rep ev mask clip hΛ hband hw h0 ht E
  have hg := graph_add (operator_positive w hn h) hj ((rep _ _).mpr (hr (w.B f)))
  refine ⟨w.B (R (w.B f)),?_,?_⟩
  · have hh := comp_bound (comp_bound hB hR) hB
    exact (((w.B.comp R).comp w.B).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [stationary_iff w hn,halfSolution,remainderSource,map_add,map_add,
    root_inverse w hn,root_inverse w hn,inverse_root w hn,smul_add]
  convert hg using 1
  abel

#print axioms off_graph
#print axioms corrected_graph
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
