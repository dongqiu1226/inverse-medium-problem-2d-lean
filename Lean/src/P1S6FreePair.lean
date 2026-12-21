import RadiationFields
import Helmholtz.P1S6Free

/-! Section 6, lines 2281–2295 and 2489–2508, C. Concrete instance
of Radiation.FreePair on the angular and spatial HS spaces. -/
noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProduct Real
namespace Helmholtz.Instability.P1HS
open FirstBorn FirstBorn.Radiation
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (p : C(Ω,ℂ)) (k : ℝ) (b : HilbertBasis ι ℂ (Waves arc))

set_option maxHeartbeats 1100000 in
theorem concrete_pair (hd : DenseRange (embed μ)) {K : Ω → Ω → ℝ}
    (hk : Integrable (Function.uncurry K) (μ.prod μ)) (hs : ∀ x y, K x y = K y x)
    {G : Waves μ →L[ℂ] Waves μ} (hg : Represents μ G (outgoing p k K)) :
    ∃ (I : Columns ι (Waves μ))
      (pair : Columns ι (Waves μ) →L[ℝ] Columns ι (Waves μ) →L[ℝ] Columns ι (Waves arc))
      (left : (Waves μ →L[ℂ] Waves μ) →L[ℝ] Op (Columns ι (Waves μ)))
      (right : Columns ι (Waves μ) → (Waves arc →L[ℂ] Waves arc) → Columns ι (Waves μ)),
      includeHS b I = incident μ p k ∧ ‖I‖^2 = μ.real univ * (2*π) ∧
      (∀ u v, includeHS b (pair u v) = gamma • ((includeHS b u)† ∘L includeHS b v)) ∧
      (∀ u v, ‖pair u v‖ ≤ ‖includeHS b u‖ * ‖v‖) ∧
      (∀ u v, ‖pair u v‖ ≤ ‖u‖ * ‖v‖) ∧
      (∀ A v, includeHS b (left A v) = A ∘L includeHS b v) ∧
      (∀ A v, ‖left A v‖ ≤ ‖A‖ * ‖v‖) ∧
      (∀ A : Waves μ →L[ℂ] Waves μ, A† = A → ∀ x y, pair (left A x) y = pair x (left A y)) ∧
      FreePair pair (includeHS b) k I (left G) (left (G†)) right := by
  obtain ⟨I,hI,hn⟩ := incident_columns μ p k b
  obtain ⟨pair,hp,ha,hb⟩ := normalized (Y := Waves μ) b
  obtain ⟨left,hl,hbound⟩ := left_action (Y := Waves μ) (Z := Waves μ) b
  have hr (v : Columns ι (Waves μ)) (A : Waves arc →L[ℂ] Waves arc) :
      ∃ w, includeHS b w = includeHS b v ∘L A :=
    (right_exists b b A v).imp (fun _ h => h.1)
  choose right hr using hr
  refine ⟨I,pair,left,right,hI,hn,hp,ha,hb,hl,hbound,?_,
    pair_skew b hp,?_,?_,?_⟩
  · intro A hA x y
    exact pair_adjoint b hp A (hl A x) (by rw [hA]; exact hl A y)
  · intro x y A
    exact pair_right b hp A (hr y A)
  · intro x y
    exact pair_adjoint b hp G (hl G x) (hl (G†) y)
  intro y
  exact pair_jump b hp G k (by rw [hI]; exact free_jump μ p k hd hk hs hg)
    (hl G y) (hl (G†) y) (hr I (flux pair (includeHS b) k I y))

#print axioms concrete_pair
end Helmholtz.Instability.P1HS
