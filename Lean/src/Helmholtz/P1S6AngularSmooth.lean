import Helmholtz.P1S6AngularReduction

/-! Lemma 6.3, lines 2513–2555. Class C. Every logarithmic derivative jet is genuinely differentiable in the Hilbert–Schmidt topology on an open interval. No estimate on a conventionally defined derivative at a singular point is used. -/
noncomputable section
open Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Model GeneratorScales Original
variable {ι X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (b : HilbertBasis ι ℂ X) {k : ℝ} {O : Set ℝ}

theorem regular_generator (hk : 1 ≤ k) (ho : IsOpen O) {u : ℝ} (hu : u ∈ O)
    (G : ℝ → Act Y) (Q L : Act Y) (U : Columns ι Y) (f : ℝ → Columns ι X)
    (hg : ∀ t ∈ O, ∀ s ∈ O, ∀ v, G s v - G t v = (s-t) • G t (Q (G s v)))
    (hf : ∀ t ∈ O, includeHS b (f t) = ((k:ℂ)^2*gamma) •
      ((includeHS b (columnTotal b G Q L U t))† ∘L
        (Q ∘L includeHS b (columnTotal b G Q L U t)))) (j : ℕ) :
    DifferentiableAt ℝ (iteratedDeriv j f) u := by
  obtain ⟨pair,hpair,_,hcontr⟩ := normalized (Y:=Y) b
  let C := 1 + ‖G u‖ + ‖Q‖ + ‖L + u • Q‖ + ‖U‖
  have hc : 1 ≤ C := by
    unfold C
    linarith [norm_nonneg (G u),norm_nonneg Q,norm_nonneg (L + u • Q),norm_nonneg U]
  have he (t : ℝ) (ht : t ∈ O) := represent b pair hpair (hf t ht)
  have hG : ‖realAction b (G u)‖ ≤ C*k := by
    refine (realAction_bound b _).trans (le_trans ?_
      (le_mul_of_one_le_right (zero_le_one.trans hc) hk))
    unfold C
    linarith [norm_nonneg Q,norm_nonneg (L + u • Q),norm_nonneg U]
  have hQ : ‖realAction b Q‖ ≤ C := by
    refine (realAction_bound b _).trans ?_
    unfold C
    linarith [norm_nonneg (G u),norm_nonneg (L + u • Q),norm_nonneg U]
  have hL : ‖realAction b L + u • realAction b Q‖ ≤ C := by
    rw [action_affine]
    refine (realAction_bound b _).trans ?_
    unfold C
    linarith [norm_nonneg (G u),norm_nonneg Q,norm_nonneg U]
  have hU : ‖U‖ ≤ C := by
    unfold C
    linarith [norm_nonneg (G u),norm_nonneg Q,norm_nonneg (L + u • Q)]
  exact (direct_jet (m:=j+1) (fun s => realAction b (G s)) (realAction b Q)
    (realAction b L) U pair hcontr hc hk ho hu (lift_res b G Q hg) hG hQ hL hU he).diff
    j (Nat.lt_succ_self _) u hu

#print axioms regular_generator
end Helmholtz.Instability.P1HS

