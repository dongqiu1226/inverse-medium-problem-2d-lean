import NextB2FourierJet

/-! Putting the derivative fields into the two Riesz rows.
The small constant A from the change of variables controls their
cost even if the ambient chart constant C is later increased. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open MeasureTheory Filter FourierTransform Set Metric
set_option maxHeartbeats 2700000

variable {s : Survey} {S : Set Medium} {a : Medium} {g : Coeffs} {l : ℕ}
  {R c B U D C L H A c₀ : ℝ} {w : Phase} {k : Coefficients}

def makeJets (hk : ∀ j i, Amplitude (k j i) L)
    (hr : ∀ᵐ q ∂incomingMeasure s.b, ChordE (rayE s a q) (actualExit s.b a q) H)
    (hc : 0 < c₀) (ha : ∀ x, c₀ ≤ a.n x)
    (hH : H ≤ C) (hL : (∫ z, envelope3 L z)/c₀ ≤ C) : AngularJetsE s a C where
  coeff := chordCoeff s a k
  rays := hr.mono fun _ hq => chord_grow hq hH
  bound := Eventually.of_forall fun q t _ j i => (chord_size hk hc ha s q t j i).trans hL

def makeDerivative (hs : s.Valid S) (ha : a ∈ S) (h : LocalGeometry s a g R c B U D)
    (hC : backCost s U D ≤ C) (b : BoundsE l C)
    (W : WeightE s C) (hW : W.W = weightOut s a)
    (e : EndpointE s A) (hA : 0 < A) (hAC : A ≤ C)
    (hM : Motion s a e k) (hk : ∀ j i, Amplitude (k j i) L)
    (hr : ∀ᵐ q ∂incomingMeasure s.b, ChordE (rayE s a q) (actualExit s.b a q) H)
    (hc : 0 < c₀) (hn : ∀ x, c₀ ≤ a.n x)
    (hH : H ≤ C) (hL : (∫ z, envelope3 L z)/c₀ ≤ C)
    (hJ : jetPrice s U D L A ≤ C) (hw : firstRegular w) (ht : periodic2 w (period s.b)) :
    DifferentiatedE (makeBack hs ha h hC (raiseEndpoint e hA.le hAC) b W hW)
      w ((makeJets hk hr hc hn hH hL).rows b) where
  D := jetField s a e k w
  first := jet_int h.polar e hk w
  real j := Eventually.of_forall (jet_real s a e k w j)
  derivative j := by
    change 𝓕 (jetField s a e k w j) =
      dSymbolE j*𝓕 (liftBack h.polar ((raiseEndpoint e hA.le hAC).read w))
    rw [raise_read e hA.le hAC hw.1,funext (Real.fourier_congr_ae (liftBack_ae h.polar (e.read w)))]
    exact fourier_jet h.polar hM hk hw ht
      (product_int h.symbols.outer (back_int h.polar _).ofReal) j
  half j := by
    have hn' : 0 ≤ sobOne (period s.b) w := Real.sqrt_nonneg _
    exact positive_grow (jet_mass hs ha h e hA hk hw j)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ hn') (by norm_num))
  change := tested_change h.polar e hk hw ht

end Helmholtz.Simple.Upper.HalfOrder
end
