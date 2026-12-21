import P1S6Green
import Helmholtz.P1S6VolumeResolvent
import Helmholtz.P1S6AngularReduction

/-! Section 6, lines 2281–2295, 2490–2583, C. An actual Hilbert–Schmidt logarithmic derivative and unitarity on the open resolvent set, starting from a single free volume equation and the physical readout. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Model
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (p : C(Ω,ℂ)) (b : HilbertBasis ι ℂ (Waves arc))

theorem total_formula {G : ℝ → Act (Waves μ)} {Q L : Act (Waves μ)}
    {U : Columns ι (Waves μ)} {k : ℝ} (hu : includeHS b U = incident μ p k)
    (t : ℝ) (g : Waves arc) :
    includeHS b (columnTotal b G Q L U t) g =
      incident μ p k g + G t ((L+t • Q) (incident μ p k g)) := by
  have he : includeHS b (columnTotal b G Q L U t) =
      includeHS b U + (G t) ∘L ((L+t • Q) ∘L includeHS b U) := by
    apply eq_of_columns b
    intro j
    rw [column,total_column]
    change _ = includeHS b U (b j) + G t ((L+t • Q) (includeHS b U (b j)))
    exact congrArg (fun y => y + G t ((L+t • Q) y)) (column b U j).symm
  rw [he,hu]
  rfl

set_option maxHeartbeats 2000000 in
theorem lift_green {G : ℝ → Act (Waves μ)} {Q L F : Act (Waves μ)}
    {U : Columns ι (Waves μ)} {k : ℝ} (hk : 0 < k)
    (hu : includeHS b U = incident μ p k)
    (hd : DenseRange (embed μ)) {K : Ω → Ω → ℝ}
    (hint : Integrable (Function.uncurry K) (μ.prod μ)) (hsym : ∀ x y, K x y = K y x)
    (hf : Represents μ F (outgoing p k K)) (hl : L† = L) (hq : Q† = Q)
    {O : Set ℝ} (ho : IsOpen O)
    (hfree : ∀ t ∈ O, ∀ y, G t y = F (y + (L+t • Q) (G t y)))
    (hzero : ∀ t ∈ O, ∀ y, y = F ((L+t • Q) y) → y = 0)
    {S : ℝ → Act (Waves arc)}
    (hS : ∀ t ∈ O, ∀ g, (alpha k • ((S t - 1) g) : Waves arc) =ᵐ[arc]
      fun θ => amplitude k * ∫ x, conj (planePhase k (p x) θ) *
        ((L+t • Q) (includeHS b (columnTotal b G Q L U t) g)) x ∂μ) :
    ∃ f : ℝ → Columns ι (Waves arc), ∀ t ∈ O, DifferentiableAt ℝ S t ∧
      star (S t) * S t = 1 ∧ S t * star (S t) = 1 ∧
      includeHS b (f t) = star (S t) * deriv S t ∧
      includeHS b (f t) = ((k:ℂ)^2*gamma) •
        ((includeHS b (columnTotal b G Q L U t))† ∘L
          (Q ∘L includeHS b (columnTotal b G Q L U t))) := by
  classical
  have hv (t : ℝ) (ht : t ∈ O) (g : Waves arc) :
      includeHS b (columnTotal b G Q L U t) g =
        incident μ p k g + F ((L+t • Q) (includeHS b (columnTotal b G Q L U t) g)) := by
    rw [total_formula μ p b hu]
    exact volume_solution G Q L F hfree ht _
  let good (t : ℝ) (v : Columns ι (Waves arc)) :=
    DifferentiableAt ℝ S t ∧ star (S t) * S t = 1 ∧ S t * star (S t) = 1 ∧
      includeHS b v = star (S t) * deriv S t ∧
      includeHS b v = ((k:ℂ)^2*gamma) •
        ((includeHS b (columnTotal b G Q L U t))† ∘L
          (Q ∘L includeHS b (columnTotal b G Q L U t)))
  have hg (t : ℝ) (ht : t ∈ O) : ∃ v, good t v := by
    obtain ⟨_,hs,hu',hv',he,v,hv'',_⟩ := concrete_green μ p k b hk hd hint hsym hf hl hq ho ht
      (left_inverse G Q L F hfree hzero ht) hv hS
    exact ⟨v,hs,hu',hv',hv'',hv''.trans he⟩
  refine ⟨fun t => if ht : t ∈ O then Classical.choose (hg t ht) else 0,?_⟩
  intro t ht
  simp only [dif_pos ht]
  exact Classical.choose_spec (hg t ht)


#print axioms total_formula
#print axioms lift_green
end Helmholtz.Instability.P1HS

