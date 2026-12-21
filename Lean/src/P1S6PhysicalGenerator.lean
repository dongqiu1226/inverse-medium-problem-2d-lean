import P1S6PhysicalLog

/-! Section 6, lines 2281–2295, 2490–2583, C. All positive wavenumbers above one, with the original scattering normalization. The open resolvent equation, domain identities and free compositions appear explicitly. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Model
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (p : C(Ω,ℂ)) (b : HilbertBasis ι ℂ (Waves arc))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Model E) (lee : LeeFlow (Phase E)) (e : OrthonormalBasis (Fin 2) ℝ E)
  (A : Op E (Act (Waves μ))) (P D : CompOp E (Act (Waves μ)))

set_option maxHeartbeats 2400000 in
theorem physical_estimate (bg : M.Background)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    {C D₀ : ℝ} (hc : 1 ≤ C) (hd : 0 < D₀) (m L : ℕ) :
    ∃ S₀ K₀ : ℝ, 1 ≤ S₀ ∧ 0 < K₀ ∧ ∃ Z : ℕ, ∀ x : Regime, S₀ ≤ x.N → x.h ≤ 1 →
    ∀ (S : ℝ → Act (Waves arc)) (G : ℝ → Act (Waves μ)) (Q L₀ : Act (Waves μ))
      (U : Columns ι (Waves μ)) (F cut : Act (Waves μ)) (K : Ω → Ω → ℝ) (O : Set ℝ),
    DenseRange (embed μ) → Integrable (Function.uncurry K) (μ.prod μ) → (∀ y z, K y z = K z y) →
    Represents μ F (outgoing p x.h⁻¹ K) → ‖F‖ ≤ C*x.h⁻¹ →
    includeHS b U = incident μ p x.h⁻¹ →
    L₀† = L₀ → Q† = Q → IsOpen O → (∀ u, |u| ≤ (x.N^3)⁻¹ → u ∈ O) →
    (∀ u ∈ O, ∀ y, G u y = F (y + (L₀+u • Q) (G u y))) →
    (∀ u ∈ O, ∀ y, y = F ((L₀+u • Q) y) → y = 0) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖G u‖ ≤ C*x.h⁻¹) →
    (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖L₀ + u • Q‖ ≤ C) → ‖Q‖ ≤ C →
    (∀ u ∈ O, ∀ g, (alpha x.h⁻¹ • ((S u - 1) g) : Waves arc) =ᵐ[arc]
      fun θ => amplitude x.h⁻¹ * ∫ z, conj (planePhase x.h⁻¹ (p z) θ) *
        ((L₀+u • Q) (includeHS b (columnTotal b G Q L₀ U u) g)) z ∂μ) →
    (x.N < x.h⁻¹ →
      Q = M.signal A x ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ∀ v, cut ((L₀ + u • Q) v) = (L₀ + u • Q) v) ∧
      (∀ u, ∀ hu : |u| ≤ (x.N^3)⁻¹, scalarDomain M lee e A P D
        (atParam x u hu) (depth m) (columnTotal b G Q L₀ U u)) ∧
      (∀ u, |u| ≤ (x.N^3)⁻¹ → ‖(M.incomingAt lee e A (depth m) x u).comp (F.comp cut)‖ ≤
        D₀*x.h^(depth m)*x.N^L ∧ ‖(M.incomingAt lee e A (depth m) x u)† ∘L (F.comp cut)‖ ≤
        D₀*x.h^(depth m)*x.N^L)) →
    ∃ f : ℝ → Columns ι (Waves arc),
      (∀ u ∈ O, DifferentiableAt ℝ S u ∧ star (S u) * S u = 1 ∧ S u * star (S u) = 1 ∧
        includeHS b (f u) = star (S u) * deriv S u) ∧
      ‖iteratedDeriv m f x.b‖ ≤ K₀*x.h⁻¹^(3/2:ℝ)*x.N^Z := by
  let H := max C (max (Real.sqrt (8*π*C)) (Real.sqrt (μ.real univ*(2*π))))
  have hC : C ≤ H := le_max_left _ _
  obtain ⟨S₀,K₀,h₀,hk₀,Z,h⟩ := angular_reduction b M lee e A P D bg hl hr hz (hc.trans hC) hd m L
  refine ⟨S₀,K₀,h₀,hk₀,Z,?_⟩
  intro x hn hh S G Q L₀ U F cut K O hem hint hsym hf hfn hu hl₀ hq ho hs hfree hzero hres hm hq' hS hup
  have hk := inv_pos.mpr x.hp
  obtain ⟨f,hf'⟩ := lift_green μ p b hk hu hem hint hsym hf hl₀ hq ho hfree hzero hS
  refine ⟨f,fun u hb => ⟨(hf' u hb).1,(hf' u hb).2.1,(hf' u hb).2.2.1,(hf' u hb).2.2.2.1⟩,?_⟩
  obtain ⟨U',hu',he,hb⟩ := incident_decay μ p b hk (zero_le_one.trans hc) hem hint hsym hf hfn
  have heq : U' = U := faithful b (hu'.trans hu.symm)
  subst U'
  refine h x hn hh f G Q L₀ U F cut O ho hs (resolvent_law G Q L₀ F hfree hzero)
    (fun u ha => (hres u ha).trans (mul_le_mul_of_nonneg_right hC hk.le))
    (fun u ha => (hm u ha).trans hC) (hq'.trans hC) ?_ ?_ ?_ ?_
  · have he' : ‖U‖ = Real.sqrt (μ.real univ*(2*π)) := by
      rw [← he,Real.sqrt_sq (norm_nonneg _)]
    exact he'.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      (le_max_right _ _)) (by positivity))
  · intro u ha
    simpa only [Complex.ofReal_inv] using (hf' u ha).2.2.2.2
  intro hnk
  obtain ⟨he',hcut,hdom,hrr⟩ := hup hnk
  exact ⟨he',fun u hb => hfree u (hs u hb),hcut,hdom,hrr⟩


#print axioms physical_estimate
end Helmholtz.Instability.P1HS

