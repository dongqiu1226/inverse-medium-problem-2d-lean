import CnCanonicalVariation

/-!
Lemma 2.2. Choose any positive-frequency canonical free resolvent, extend
arbitrarily outside that range, and remove the k² weight locally on the
positive axis. No estimate at zero is used or claimed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
open Helmholtz.Direct.Comparison
namespace Helmholtz.WaveWindow.Control

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)


open Helmholtz.Radial

theorem free_cut {H : Profile} (h : Nicholson H) (d : Relations H)
    (hG : FreeGreen H) (hd : DiskUnique) {S : ℝ} (hS : 3/2 < S)
    (hp : PointwiseSolvable S {1}) :
    ∃ G : ℝ → Resolvent, FreeCut S G := by
  have he (k : ℝ) : ∃ R : Resolvent, 0 < k → Canonical R 1 k S := by
    by_cases hk : 0 < k
    · obtain ⟨R,hR⟩ := hp 1 rfl k hk
      exact ⟨R,fun _ ↦ hR⟩
    · exact ⟨0,fun hh ↦ (hk hh).elim⟩
  choose G hg using he
  refine ⟨G,?_⟩
  intro k hk
  refine ⟨hg _ hk,?_⟩
  have hc := weighted_free_continuous h d hd hG hS G hg hk
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hi : ContinuousAt (fun t : ℝ ↦ ((t:ℂ)^2)⁻¹) k :=
    ((Complex.continuous_ofReal.pow 2).continuousAt.inv₀ (pow_ne_zero _ hn))
  have ha : (fun t : ℝ ↦ ((t:ℂ)^2)⁻¹ • ((t:ℂ)^2 • G t)) =ᶠ[𝓝 k] G := by
    filter_upwards [Ioi_mem_nhds hk] with t ht
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
    exact inv_smul_smul₀ (pow_ne_zero 2 ht') (G t)
  unfold ContinuousAt
  rw [← ha.eq_of_nhds]
  exact (hi.smul hc).tendsto.congr' ha

#print axioms free_cut

end Helmholtz.WaveWindow.Control
end
