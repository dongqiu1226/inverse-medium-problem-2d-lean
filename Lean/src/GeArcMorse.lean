import GeArcCorrectorBound

/-!
Lemma 5.6, lines 1749–1757 and 1776–1845. Classification C.
The stationary part is now stated for the untransformed integral.
The second derivative, reference comparison and cutoff hypotheses
refer exclusively to the original centered coordinate.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def chartCost (R α β M U : ℝ) :=
  max 0 (max (correctorCost α M)
    (max (mainJetCost α β M U) (nearJetCost R α β M)))

def Reference (R α β b M ρ : ℝ) (F A : Trace) :=
  ∃ (q : Morse R α β) (G D : Trace),
    Whole R G ∧ (fun t ↦ (G t).v) = q.h ∧ Whole R D ∧
    Vanish D (q.inv (-b)) ∧ Vanish D (q.inv b) ∧
    Weighted R M 1 G ∧ Weighted R M 1 D ∧ Nearby R M ρ F G ∧ Nearby R M ρ A D

variable {R α β b M U r k L σ ρ s : ℝ}

theorem chart_bounds_cost (R α β M U : ℝ) :
    0 ≤ chartCost R α β M U ∧ correctorCost α M ≤ chartCost R α β M U ∧
    mainJetCost α β M U ≤ chartCost R α β M U ∧
    nearJetCost R α β M ≤ chartCost R α β M U := by
  unfold chartCost
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem Morse.reference (p : Morse R α β) (hR : 0 < R) (ha : 0 < α)
    (hb : 0 < b) (hu : b < R*Real.sqrt α) (hr : 0 < ρ) (hU : 1 ≤ U)
    {F A : Trace} (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h) (hA : Whole R A)
    (he : Vanish A (p.inv (-b))) (he' : Vanish A (p.inv b))
    (h₁ : TraceBound R M F) (h₂ : TraceBound R M A) (h : Reference R α β b M ρ F A) :
    ∃ q : Amp b, Strong q (chartCost R α β M U) 1 ∧
      Weak ((p.amplitude ha hu hf hp hA he he').sub q) (chartCost R α β M U) ρ := by
  obtain ⟨q,G,D,hg,hq,hD,hj,hj',hG,hD',hc,hd⟩ := h
  have ht := chart_bounds_cost R α β M U
  exact ⟨q.amplitude ha hu hg hq hD hj hj',
    (q.strong hR ha hb hu zero_lt_one hU hg hq hD hj hj' hG hD').mono ht.2.2.1,
    (p.weak q hR ha hb hu hr hf hg hA hD hp hq h₁ h₂ hG.1 hD'.1 hc hd
      he he' hj hj').mono hr.le ht.2.2.2⟩

#print axioms chart_bounds_cost
#print axioms Morse.reference
end Helmholtz.Simple.FiniteMorse.RealArc
end
