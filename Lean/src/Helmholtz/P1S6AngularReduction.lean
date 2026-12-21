import Helmholtz.P1S6Domain

/-! Section 6, lines 2281–2295, 2490–2583, C. Reduction to spatial L² operators, the scalar differential equation and a physical Herglotz input. The resulting estimate is in the true Hilbert–Schmidt norm. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProduct Real
namespace Helmholtz.Instability.P1HS
open GeneratorScales Original P1Flow P1Flow.Model

variable {ι X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (b : HilbertBasis ι ℂ X)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Model E) (lee : LeeFlow (Phase E)) (e : OrthonormalBasis (Fin 2) ℝ E)
  (A : Op E (Act Y)) (P D : CompOp E (Act Y))

theorem represent (pair : Columns ι Y →L[ℝ] Columns ι Y →L[ℝ] Columns ι X)
    (hp : ∀ u v, includeHS b (pair u v) = gamma • ((includeHS b u)† ∘L includeHS b v))
    {f : Columns ι X} {k : ℝ} {Q : Act Y} {v : Columns ι Y}
    (h : includeHS b f = ((k:ℂ)^2*gamma) •
      ((includeHS b v)† ∘L (Q ∘L includeHS b v))) :
    f = k^2 • pair v (realAction b Q v) := by
  apply faithful b
  rw [h,map_smul,hp]
  change _ = (k^2:ℝ) • gamma • ((includeHS b v)† ∘L includeHS b (action b Q v))
  rw [action_eq,← Complex.coe_smul,Complex.ofReal_pow,smul_smul]

set_option maxHeartbeats 1600000 in
theorem angular_reduction (bg : M.Background)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    {C D₀ : ℝ} (hc : 1 ≤ C) (hd : 0 < D₀) (m L : ℕ) :
    ∃ S K : ℝ, 1 ≤ S ∧ 0 < K ∧ ∃ Z : ℕ, ∀ x : Regime, S ≤ x.N → x.h ≤ 1 →
    ∀ (f : ℝ → Columns ι X) (G : ℝ → Act Y) (Q L₀ : Act Y) (U : Columns ι Y)
      (free cut : Act Y) (O : Set ℝ),
    IsOpen O → (∀ u, |u| ≤ (x.N^3)⁻¹ → u ∈ O) →
    (∀ t ∈ O, ∀ s ∈ O, ∀ v, G s v - G t v = (s-t) • G t (Q (G s v))) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖G u‖ ≤ C*x.h⁻¹) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖L₀ + u • Q‖ ≤ C) →
    ‖Q‖ ≤ C → ‖U‖ ≤ C → ‖includeHS b U‖ ≤ C*x.h⁻¹^(-(1/2:ℝ)) →
    (∀ u ∈ O, includeHS b (f u) = ((x.h⁻¹:ℂ)^2*gamma) •
      ((includeHS b (columnTotal b G Q L₀ U u))† ∘L
        (Q ∘L includeHS b (columnTotal b G Q L₀ U u)))) →
    (x.N < x.h⁻¹ →
      Q = M.signal A x ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ∀ v, G u v = free (v + (L₀ + u • Q) (G u v))) ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ∀ v, cut ((L₀ + u • Q) v) = (L₀ + u • Q) v) ∧
      (∀ u, ∀ hu : |u| ≤ (x.N^3)⁻¹, scalarDomain M lee e A P D
        (atParam x u hu) (depth m) (columnTotal b G Q L₀ U u)) ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖(M.incomingAt lee e A (depth m) x u).comp (free.comp cut)‖ ≤
        D₀*x.h^(depth m)*x.N^L ∧ ‖(M.incomingAt lee e A (depth m) x u)† ∘L (free.comp cut)‖ ≤
        D₀*x.h^(depth m)*x.N^L)) →
    ‖iteratedDeriv m f x.b‖ ≤ K*x.h⁻¹^(3/2:ℝ)*x.N^Z := by
  obtain ⟨pair,hpair,hsharp,hcontr⟩ := normalized (Y:=Y) b
  let T := action (Y:=Y) b
  obtain ⟨S,K,hS,hK,Z,h⟩ := M.generator_reduction lee e
    (pushOp T A) (pushPair T P) (pushPair T D) pair bg
    (push_left T e A P (action_bound b) hl) (push_right T e A D (action_bound b) hr)
    (push_zero T A (action_bound b) hz) hc hd m L
  refine ⟨S,K,hS,hK,Z,?_⟩
  intro x hn hh f G Q L₀ U free cut O ho hs hg hres hm hq hu hi hf hhi
  let R := M.incomingAt lee e A (depth m) x
  refine h x hn hh f (fun u => realAction b (G u)) (realAction b Q) (realAction b L₀)
    U (T free) (T cut) (fun u => T ((R u)†)) O ho hs hcontr (lift_res b G Q hg)
    (fun u hb => (realAction_bound b _).trans (hres u hb)) ?_
    ((realAction_bound b Q).trans hq) hu ?_ ?_
  · intro u hb
    rw [action_affine]
    exact (realAction_bound b _).trans (hm u hb)
  · intro u hb
    apply represent b pair hpair
    simpa only [Complex.ofReal_inv,columnTotal] using hf u hb
  intro hnk
  obtain ⟨hq',hfree,hcut,hdom,he⟩ := hhi hnk
  refine ⟨?_,fun w => (hsharp U w).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)),
    fun u hb => lift_free b _ _ _ _ _ (hfree u hb),
    fun u hb => lift_cut b _ _ _ _ (hcut u hb),
    fun u hb => column_domain b M lee e A P D pair hpair (hdom u hb),?_,?_⟩
  · intro v
    change T Q v = T (M.signal A x) v
    rw [hq']
  · intro u _ a d
    rw [M.push_incoming]
    exact action_adjoint b pair hpair (R u) a d
  intro u hb
  rw [M.push_incoming]
  unfold T
  rw [← action_comp,← action_comp,← action_comp]
  exact ⟨(action_bound b _).trans (he u hb).1,(action_bound b _).trans (he u hb).2⟩


#print axioms represent
#print axioms angular_reduction
end Helmholtz.Instability.P1HS

