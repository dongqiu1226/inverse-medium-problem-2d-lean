import PhaseScale
import Helmholtz.OpticalComparison

/-!
Lemmas 5.3 and 5.4. Classification C. The actual travel-time gap in
optical_rigidity and in the wrapped phase energy must refer to the same
two media, endpoint coordinates and minimizing families.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalEstimate
open Helmholtz.Data MeasureTheory Set Metric Filter
open Helmholtz.Simple.OpticalComparison
open scoped Topology ContDiff Real

theorem optical_bound {b : ℝ} (hb : 1 < b)
    {d a : Medium} {η γ : OpticalComparison.Rays}
    {q p : OpticalComparison.Boundary}
    (hd : Minimizing b d η) (ha : Minimizing b a γ)
    (hj' : Joint η) (hj : Joint γ)
    (hq : Incoming b (travel d η) q) (hp : Incoming b (travel a γ) p)
    (hs' : Santalo b d η q) (hs : Santalo b a γ p)
    (hz : FlatDiagonal b (gap d a η γ))
    {M : ℝ} (hc : PhaseLift.Regular (gap d a η γ) M) :
    2 * π * ‖opticalL2 d b - opticalL2 a b‖^2 ≤
      PhaseLift.energy (period b) (PhaseLift.tangent (gap d a η γ)) := by
  have hcont : Continuous (Function.uncurry (tangent (gap d a η γ))) := by
    have hsymmetric (s t : ℝ) : gap d a η γ s t = gap d a η γ t s := by
      unfold gap
      rw [travel_symmetric hd s t, travel_symmetric ha s t]
    have hswap : Function.uncurry (tangent (gap d a η γ)) =
        Function.uncurry (PhaseLift.tangent (gap d a η γ)) ∘ Prod.swap := by
      funext z
      change deriv (gap d a η γ z.1) z.2 =
        deriv (fun x => gap d a η γ x z.1) z.2
      rw [show gap d a η γ z.1 = (fun x => gap d a η γ x z.1) from
        funext (hsymmetric z.1)]
    rw [hswap]
    exact (PhaseLift.tangent_cont hc).comp continuous_swap
  have hhi := optical_rigidity hb hd ha hj' hj hq hp hs' hs hz hcont
  simpa only [periodSq,box,PhaseLift.energy,PhaseLift.boxMass,PhaseLift.tangent,tangent]
    using hhi

theorem optical_single {b : ℝ} (hb : 1 < b)
    {d a : Medium} {η γ : OpticalComparison.Rays}
    {q p : OpticalComparison.Boundary}
    (hd : Minimizing b d η) (ha : Minimizing b a γ)
    (hj' : Joint η) (hj : Joint γ)
    (hq : Incoming b (travel d η) q) (hp : Incoming b (travel a γ) p)
    (hs' : Santalo b d η q) (hs : Santalo b a γ p)
    (hz : FlatDiagonal b (gap d a η γ))
    {M k r h : ℝ} (hc : PhaseLift.Regular (gap d a η γ) M)
    (hpx : ∀ y, Function.Periodic (fun x => gap d a η γ x y) (period b))
    (hpy : ∀ x, Function.Periodic (gap d a η γ x) (period b))
    (hz' : ∀ y ∈ Icc (0:ℝ) (period b), gap d a η γ y y = 0)
    (hm : 0 ≤ M) (hr : 0 < r) (hrL : 5*r ≤ period b)
    (hr₅ : |k| * M*(2*r)^5 ≤ 1/2)
    (he : 76880 * PhaseLift.boxMass (period b)
      (PhaseLift.discrepancy (PhaseLift.scaled k (gap d a η γ))) < r^2)
    (hh : 0 ≤ h) :
    (2*k/π)^2 * ((12*h)^2 * (2*π*‖opticalL2 d b - opticalL2 a b‖^2)) ≤
      1040 * PhaseLift.boxMass (period b)
        (PhaseLift.discrepancy (PhaseLift.scaled k (gap d a η γ))) +
      (2*k/π)^2 * (12800 * (period b)^2 * M^2 * h^10) := by
  have hI := PhaseLift.scaled_interpolation hc hpx hpy hz' hm hr hrL hr₅ he hh
  refine le_trans ?_ hI
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (optical_bound hb hd ha hj' hj hq hp hs' hs hz hc)
      (sq_nonneg _)) (sq_nonneg _)

theorem optical_balanced {b : ℝ} (hb : 1 < b)
    {d a : Medium} {η γ : OpticalComparison.Rays}
    {q p : OpticalComparison.Boundary}
    (hd : Minimizing b d η) (ha : Minimizing b a γ)
    (hj' : Joint η) (hj : Joint γ)
    (hq : Incoming b (travel d η) q) (hp : Incoming b (travel a γ) p)
    (hs' : Santalo b d η q) (hs : Santalo b a γ p)
    (hz : FlatDiagonal b (gap d a η γ))
    {M k r h : ℝ} (hc : PhaseLift.Regular (gap d a η γ) M)
    (hpx : ∀ y, Function.Periodic (fun x => gap d a η γ x y) (period b))
    (hpy : ∀ x, Function.Periodic (gap d a η γ x) (period b))
    (hz' : ∀ y ∈ Icc (0:ℝ) (period b), gap d a η γ y y = 0)
    (hm : 0 ≤ M) (hk : 0 < k) (hr : 0 < r) (hrL : 5*r ≤ period b)
    (hr₅ : |k| * M*(2*r)^5 ≤ 1/2)
    (he : 76880 * PhaseLift.boxMass (period b)
      (PhaseLift.discrepancy (PhaseLift.scaled k (gap d a η γ))) < r^2)
    (hh : 0 < h)
    (hbalance : PhaseLift.boxMass (period b)
      (PhaseLift.discrepancy (PhaseLift.scaled k (gap d a η γ))) ≤
      (2*k/π)^2 * ((period b)^2*M^2*h^10)) :
    2*π*‖opticalL2 d b - opticalL2 a b‖^2 ≤ 97 * (period b)^2*M^2*h^8 := by
  have hg := PhaseLift.gap_energy hc hpx hpy hz' hm hr hrL hr₅ he
  have he' := le_of_mul_le_mul_left (hg.trans hbalance) (by positivity : 0 < (2*k/π)^2)
  have hL : 0 ≤ period b := by linarith
  exact (optical_bound hb hd ha hj' hj hq hp hs' hs hz hc).trans
    (PhaseLift.balanced hL hc hm hpx hh he')

#print axioms optical_bound
#print axioms optical_single
#print axioms optical_balanced
end Helmholtz.Simple.OpticalEstimate
end
