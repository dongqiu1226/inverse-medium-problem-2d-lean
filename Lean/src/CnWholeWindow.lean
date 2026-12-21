import CnIntrinsicGraf
import CnFrequencyMean

/-!
Proposition 3.3, lines 697–704. Select the Graf constants before both
media, all data, frequencies and harmonic inputs. The pair of approximants
is taken from the actual outgoing patterns associated to one map F.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)


open Helmholtz.Radial.SignedGraf (Recurrence)

def allTrials (A : Set Medium) (F : Forward) (α K₀ D L c : ℝ) :=
  ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, 1 ≤ M → 16*K ≤ (M:ℝ) →
  ∀ k ∈ Icc (α*K) K, ∀ n ∈ A, ∀ (U : TotalField), Physical F n k U →
  ∀ X : ℝ, 0 ≤ X → ∀ u : Field, EntireSlice n k u (D*(1+k)^3*X) →
    TrialAt U u X K L c M

theorem trial_window {H : Profile} (h : Nicholson H) (d : Relations H)
    (hr : Recurrence H) (hg : GrafFormula H) (hG : FreeGreen H) (hP : Herglotz)
    (hp : PoissonInteriorL2) (hl : Lippmann H) (hc : DirectLocal)
    {K₀ α B C D : ℝ} (hα : 0 < α) (hα' : α < 1) (hK₀ : 0 < K₀)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {A : Set Medium} {R : Medium → ℝ → Resolvent}
    (hA : ∀ n ∈ A, OriginalMedium n) (hb : ∀ n ∈ A, ∀ x, |n x-1| ≤ B)
    (hR : ∀ n ∈ A, ∀ k : ℝ, 0 < k → cutResolvent (R n k) n k 7 7)
    (hcut : ResolventBound A R (α*K₀) C) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ F : Forward, allTrials A F α K₀ D L c := by
  have ha := mul_pos hα hK₀
  obtain ⟨L,c,hL,hc',he⟩ := lemma_3_2 h d hr hg hG hP hp.continuous_data
    hα hα' hK₀ hB hC hD hA hb (fun n hn k hk ↦
      small_resolvent (hR n hn k (ha.trans_le hk))) hcut
  refine ⟨L,c,hL,hc',?_⟩
  intro F K hK N hN hN' k hk n hn U hU X hX u hu
  have hk' := (mul_pos hα (hK₀.trans_le hK)).trans_le hk.1
  exact he _ hK _ hN hN' _ hk _ hn U
    (physical_rows h d hl hG hP hc hk' (hA _ hn) hU) _ hX _ hu

variable {A : Set Medium} {n m : Medium} {H : Profile} {F : Forward}
variable {α K₀ a C L c D T K : ℝ} {U V : ℂ → Field} {u v : Field}

theorem allTrials.measured (ht : allTrials A F α K₀ D L c)
    (h : Nicholson H) (d : Relations H) (hl : Lippmann H) (hc : DirectLocal)
    (hs : OutgoingHankel H) (ho : ExteriorModes H) (hP : CircleParseval)
    (hα : 0 < α) (hK₀ : 0 < K₀)
    (hC : 0 < C) (had : DualConstant C) (hD : 0 ≤ D) (hL : 0 < L) (hc' : 0 < c)
    (hA : ∀ n ∈ A, OriginalMedium n) (hF : PhysicalMap A F) (hn : n ∈ A) (hm : m ∈ A)
    (hu : EntireFamily n u D T U) (hv : EntireFamily m v D T V)
    (hK : K₀ ≤ K) (M : ℕ) (hM : 1 ≤ M) (hM' : 16*K ≤ (M:ℝ))
    (k : ℝ) (hk : k ∈ Icc (α*K) K) :
    ‖scalar n m U V k‖ ≤ diskNorm 7 u*diskNorm 7 v*
      (MeasuredCost (α*K₀) L * Real.exp (2*L*penalty K M)*error F n m k +
        replacingCost C L D c * Real.exp (-(c/2)*(M:ℝ))*negative n m) := by
  have h₀ := mul_pos hα hK₀
  have h₁ := (mul_le_mul_of_nonneg_left hK hα.le).trans hk.1
  have h₂ := h₀.trans_le h₁
  have h₃ := (mul_le_mul_of_nonneg_left hk.2 (by norm_num : (0:ℝ) ≤ 16)).trans hM'
  obtain ⟨P,hp⟩ := hF n hn _ h₂
  obtain ⟨Q,hq⟩ := hF m hm _ h₂
  have h₄ := physical_observations hc h₂ (hA _ hn) hp
  have h₅ := physical_observations hc h₂ (hA _ hm) hq
  have hu' := hu.slice h₂
  have hv' := hv.slice h₂
  have ht' := ht K hK M hM hM' k hk
  exact band_from_trials h d hl hs ho hP h₀ h₁ h₃ hC had hD hL hc'
    (hA _ hn) (hA _ hm) h₄ h₅ (disk_nonneg _ _) (disk_nonneg _ _) hu'.1 hv'.1
    (ht' _ hn _ hp _ (disk_nonneg _ _) _ hu') (ht' _ hm _ hq _ (disk_nonneg _ _) _ hv')

#print axioms trial_window
#print axioms allTrials.measured

end Helmholtz.Direct.Comparison
end
