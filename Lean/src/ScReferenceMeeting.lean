import ScProjectedHessian

/-!
Lemma 4.8 reference meeting, lines 1221–1227. Endpoints,
initial momentum, and the optical energy come from one
reference Hamilton trajectory.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


variable {m f : Fn} {X P : ℝ → Plane} {C R E δ τ t : ℝ}

theorem exact_meeting (hu : AllUnique m) (hd : Differentiable ℝ m)
    (hb : Bounds m C) (hflat : flatOutside m R) (ho : solves m X P)
    (he : energy m X P 0 = E) (hp : 0 < E) (hδ : 0 < δ)
    (hv : ∀ x : Plane, ‖x‖ ≤ R → Positive m f δ x)
    (hy : ‖X t‖ ≤ R) (hx : X (-t) = X t) :
    2*(δ/C)*E*t^2 ≤ f (X t)-f (X 0) ∧
      ‖P (-t)‖ = ‖P t‖ ∧ 0 < ‖P (-t)+P t‖ := by
  refine ⟨?_,return_momenta hu hd hb.pos ho (he.symm ▸ hp) hx⟩
  have hy' : ‖X (-t)‖ ≤ R := by rwa [hx]
  rcases le_total 0 t with ht | ht
  · have h := two_ended_gain hd hb ho he hp hδ ht
      (fun u h ↦ hv _ (inside_segment hu hflat ho hy' hy u h))
    rw [hx] at h
    linarith only [h]
  · have h := two_ended_gain hd hb ho he hp hδ (neg_nonneg.mpr ht)
      (fun u h ↦ hv _ (inside_segment hu hflat ho (show
        ‖X (- -t)‖ ≤ R by simpa using hy) hy' u h))
    rw [neg_neg,hx,neg_sq] at h
    linarith only [h]

def orderGap (δ C E τ : ℝ) : ℝ := (δ/C)*E*τ^2/2

theorem reference_order (hu : AllUnique m) (hd : Differentiable ℝ m)
    (hb : Bounds m C) (hflat : flatOutside m R) (ho : solves m X P)
    (he : E ≤ energy m X P 0) (hp : 0 < E) (hδ : 0 < δ)
    (hv : ∀ x : Plane, ‖x‖ ≤ R → Positive m f δ x)
    (hy : ‖X t‖ ≤ R) (hx : X (-t) = X t)
    (hτ : 0 < τ) (ht : τ ≤ |t|) :
    0 < orderGap δ C E τ ∧ 4*orderGap δ C E τ ≤ f (X t)-f (X 0) ∧
      ‖P (-t)‖ = ‖P t‖ ∧ 0 < ‖P (-t)+P t‖ := by
  obtain ⟨hg,hp'⟩ := exact_meeting hu hd hb hflat ho rfl
    (hp.trans_le he) hδ hv hy hx
  have hC := zero_lt_one.trans_le hb.one
  refine ⟨by unfold orderGap; positivity,?_,hp'⟩
  have ht' : τ^2 ≤ t^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hτ.le ht 2
  rw [orderGap,show 4 * (δ / C * E * τ ^ 2 / 2) = 2*(δ/C)*E*τ^2 by ring]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) ht'
    (sq_nonneg _) (by have := hp.trans_le he; positivity)).trans hg

abbrev Ray := ℝ → (Plane × Plane)

theorem opposite_endpoint (hu : AllUnique m) (hd : Differentiable ℝ m)
    (hb : Bounds m C) {z w : Ray} (hz : actual m z) (hw : actual m w)
    (hi : z 0 = w 0) (he : 0 < energy m (fun u ↦ (z u).1) (fun u ↦ (z u).2) 0)
    {s : ℝ} (hy : (z s).1 = (w t).1) : 0 < ‖(z s).2 + (w t).2‖ := by
  have eq := hu _ _ _ _ hz hw (congrArg Prod.fst hi) (congrArg Prod.snd hi) t
  rw [← eq.2]
  exact (return_momenta hu hd hb.pos hz he (hy.trans eq.1.symm)).2

#print axioms exact_meeting
#print axioms reference_order
#print axioms opposite_endpoint

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
