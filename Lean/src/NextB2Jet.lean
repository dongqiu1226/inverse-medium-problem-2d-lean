import NextB2Endpoint
import NextB2Synthesis

/-! The three terms of the derivative, estimated separately and
then combined with the endpoint change of variables. The original
Jacobian constant A stays fixed when a common larger C is chosen. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput pull_up)
open MeasureTheory Filter FourierTransform Set Metric
set_option maxHeartbeats 2400000

abbrev Coefficients := Fin 2 → PartE → Coefficient

variable {s : Survey} {S : Set Medium} {a : Medium} {g : Coeffs}
  {R c B C D L A : ℝ} {w : Phase} {k : Coefficients}

theorem joint_part (h : firstRegular w) (i : PartE) : Joint (i.op w) := by
  cases i
  · exact h.1
  · exact h.2.1
  exact h.2.2.1

theorem part_two (hl : 0 ≤ L) (h : firstRegular w) (i : PartE) :
    twoNorm L (i.op w) ≤ sobOne L w := by
  have h₀ := energy_nonneg hl h.1
  have h₁ := energy_nonneg hl h.2.1
  have h₂ := energy_nonneg hl h.2.2.1
  apply Real.sqrt_le_sqrt
  cases i <;> simp only [PartE.op,id_eq] <;> linarith

def partField (s : Survey) (a : Medium) (e : EndpointE s A) (k : Coefficients)
    (w : Phase) (j : Fin 2) (i : PartE) := synthC s a (k j i) (e.read (i.op w))

def jetField (s : Survey) (a : Medium) (e : EndpointE s A) (k : Coefficients)
    (w : Phase) (j : Fin 2) : SpectrumE :=
  partField s a e k w j .value + partField s a e k w j .left + partField s a e k w j .right

theorem jet_real (s : Survey) (a : Medium) (e : EndpointE s A) (k : Coefficients)
    (w : Phase) (j : Fin 2) (x : Plane) : (jetField s a e k w j x).im = 0 := by
  simp [jetField,partField,synthC]

theorem jet_int (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A)
    (hk : ∀ j i, Amplitude (k j i) L) (w : Phase) (j : Fin 2) :
    Integrable (jetField s a e k w j) :=
  ((synth_int h (hk j .value) _).add (synth_int h (hk j .left) _)).add
    (synth_int h (hk j .right) _)

def jetPrice (s : Survey) (C D L A : ℝ) := 6*angularCost s C D L*A

theorem jet_mass (hs : s.Valid S) (ha : a ∈ S) (h : LocalGeometry s a g R c B C D)
    (e : EndpointE s A) (hA : 0 < A) (hk : ∀ j i, Amplitude (k j i) L)
    (hw : firstRegular w) (j : Fin 2) :
    MassE (𝓕 (jetField s a e k w j)) positiveE (jetPrice s C D L A*sobOne (period s.b) w/2) := by
  let P := partField s a e k w j
  have hi (i : PartE) : Integrable (P i) := synth_int h.polar (hk j i) _
  have hm (i : PartE) : MassE (𝓕 (P i)) positiveE
      (angularCost s C D L*(A*sobOne (period s.b) w)) := by
    refine positive_grow (synth_mass hs ha h (hk j i) (e.read (i.op w)))
      (mul_le_mul_of_nonneg_left ?_ (angular_nonneg _ _ _ (hk j i).budget))
    exact (e.bound hA _ (joint_part hw i)).trans (mul_le_mul_of_nonneg_left
      (part_two (survey_periodE s).le hw i) hA.le)
  have h₁ : 𝓕 (P .value+P .left) = 𝓕 (P .value)+𝓕 (P .left) :=
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hi .value) (hi .left)
  have h₂ : 𝓕 (jetField s a e k w j) = 𝓕 (P .value+P .left)+𝓕 (P .right) :=
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ((hi .value).add (hi .left)) (hi .right)
  rw [h₂,h₁]
  exact positive_grow (positive_add (positive_add (hm .value) (hm .left)) (hm .right))
    (le_of_eq (by unfold jetPrice;ring))

theorem synth_read (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A)
    (k : Coefficient) (hw : Joint w) :
    ∀ᵐ x ∂volume, synth s a k (e.read w) x =
      cut s x * ∫ θ, k (s.entry a x θ) x *
        Function.uncurry w (e.pt (s.entry a x θ)) ∂circle := by
  obtain ⟨T,ht⟩ := flight_exists h
  have he := pull_up ht le_rfl _ (e.values hw)
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp he] with x hx
  by_cases hz : x ∈ ball (0:Plane) s.b
  · unfold synth
    congr 1
    apply integral_congr_ae
    filter_upwards [hx hz] with θ hθ
    rw [hθ]
    rfl
  have hn := (mid_lt s).le.trans (s.hb.le.trans (show s.b ≤ ‖x‖ by simpa [mem_ball] using hz))
  rw [synth,cut_zero hn,zero_mul,zero_mul]

end Helmholtz.Simple.Upper.HalfOrder
end
