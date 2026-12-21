import HourEProject

/-! Only close media need a simple line segment of metrics. For the
remaining compact part of the product class, bound the two endpoint
jets separately and pay the reciprocal of the fixed threshold. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open MeasureTheory Set Filter
open scoped Real
set_option maxHeartbeats 2400000

variable {s : Survey} {A C δ X : ℝ} {a b : Medium} {e : EndpointE s A} {S : Set Medium}

def firstPriceE (C X : ℝ) := C*X^((2:ℝ)/3)
def secondPriceE (C X : ℝ) := C*X^((1:ℝ)/2)

theorem mixedE_price (C : ℝ) (hx : 0 ≤ X) :
    firstPriceE C X*secondPriceE C X = C^2*X^((7:ℝ)/6) := by
  unfold firstPriceE secondPriceE
  rw [mul_mul_mul_comm,← sq,← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

structure DistantE (s : Survey) (a b : Medium) (A C : ℝ) (e : EndpointE s A) where
  J : Phase
  regular : firstRegular J
  periodic : periodic2 J (period s.b)
  row : ∀ᵐ q ∂incomingMeasure s.b, travelRowE s a b q = J (e.pt q).1 (e.pt q).2
  smooth : firstRegular (timeGap s a b + timeGap s a b)
  control : ∀ j : PartE, ∀ x y, |j.op J x y| ≤ C ∧
    |j.op (timeGap s a b + timeGap s a b) x y| ≤ C

def pathCostE (s : Survey) (C δ : ℝ) :=
  max (variationCostE s C (C^2)) (2*period s.b*(2*C)/δ^((7:ℝ)/6))

structure FamilyE (s : Survey) (S : Set Medium) (a : Medium) (A C δ : ℝ)
    (e : EndpointE s A) : Prop where
  interp : ∀ b ∈ S, energyError a b < δ →
    InterpolatedE (perturbE a b) (firstPriceE C (energyError a b)) (secondPriceE C (energyError a b))
  close : ∀ b ∈ S, energyError a b < δ →
    Nonempty (RayPathE s a b A C (firstPriceE C (energyError a b))
      (secondPriceE C (energyError a b)) e)
  far : ∀ b ∈ S, δ ≤ energyError a b → Nonempty (DistantE s a b A C e)

theorem FamilyE.variation (f : FamilyE s S a A C δ e) (hs : s.Valid S) (ha : a ∈ S)
    (hb : b ∈ S) (hc : 0 < C) (hd : 0 < δ) :
    ∃ g : Phase, firstRegular g ∧ periodic2 g (period s.b) ∧
      datum s a b = e.read (phaseMix (timeGap s a b) g) ∧
      sobOne (period s.b) g ≤ pathCostE s C δ*energyError a b^((7:ℝ)/6) := by
  have hx : 0 ≤ energyError a b := norm_nonneg _
  rcases lt_or_ge (energyError a b) δ with h|h
  · obtain ⟨p⟩ := f.close b hb h
    obtain ⟨g,hg,hp,he,hb'⟩ := p.recover hs ha hc.le (f.interp b hb h) (mixedE_price C hx).le
    exact ⟨g,hg,hp,he,hb'.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity))⟩
  obtain ⟨p⟩ := f.far b hb h
  let w := timeGap s a b + timeGap s a b
  obtain ⟨hr,hop⟩ := firstE_sub p.regular p.smooth
  have hl := survey_periodE s
  refine ⟨p.J - w,hr,?_,?_,?_⟩
  · have ht := time_period s a b
    constructor
    · intro y x
      simp only [w,Pi.sub_apply,Pi.add_apply,p.periodic.1 y x,ht.1 y x]
    · intro x y
      simp only [w,Pi.sub_apply,Pi.add_apply,p.periodic.2 x y,ht.2 x y]
  · change datum s a b = e.read (w+(p.J-w))
    rw [show w+(p.J-w) = p.J by abel]
    exact e.identify hs ha p.regular.1 p.row
  · have hu := Real.rpow_le_rpow hd.le h (by norm_num : (0:ℝ) ≤ 7/6)
    have hp : 0 < δ^((7:ℝ)/6) := by positivity
    refine (sobE_of_bound hl.le (by positivity : 0 ≤ 2*C) hr ?_).trans ?_
    · intro j x y
      rw [hop,Pi.sub_apply,Pi.sub_apply,two_mul]
      exact (abs_sub _ _).trans (add_le_add (p.control j x y).1 (p.control j x y).2)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (by positivity : 0 ≤ energyError a b^((7:ℝ)/6)))
      exact (div_mul_cancel₀ _ hp.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hu (by positivity))

end Helmholtz.Simple.Upper
end
