import CnLayerTransfer

/-!
Lemma 2.1 and Appendix A, lines 2702–2817. For one fixed rough nontrapping metric select and transfer one entire smooth flow. The approximating medium, disk, extinction point, and tangent lower bounds are constructed in that order.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {m w : Fn} {C ρ R A : ℝ}

theorem punctured (hT : SurfaceTheorem) (hD : SignedCollar)
    (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hf : flatOutside m R)
    (hl : leaves m ρ) (hρ : 0 < ρ) (hR : R+1/2 ≤ ρ)
    (hw : Bump w) (hA : 0 < A)
    (ha : ∀ r : ℝ, 1 ≤ r → Mollified m A r (smooth w (logWeight m) (step r))) :
    ∃ (p : Plane) (q : Fn), p ∈ interior (Metric.closedBall (0:Plane) ρ) ∧
      ContinuousAt q p ∧
      (∀ x ∈ interior (Metric.closedBall (0:Plane) ρ), x ≠ p → q p < q x) ∧
      ∀ x ∈ interior (Metric.closedBall (0:Plane) ρ), x ≠ p → Layer m q x := by
  have hC := hm.cp
  obtain ⟨d,hδ,hb⟩ := bend_gap hm hd hl
  obtain ⟨e,he,hex⟩ := stable_exit hm hd hl
  obtain ⟨N,hN⟩ := choose_depth (2*C) ρ
  let η := min d (min e (1/(2*C)))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨r,hr,hε,hclose,htransfer⟩ :=
    choose_scale (by positivity : 0 < 2*C) hρ hδ hA hη (jet_pos hC) N
  let f := smooth w (logWeight m) (step (r^3))
  let n := rebuild f
  have hμ : Mollified m A (r^3) f := ha _ (one_le_pow₀ hr)
  have hs : ContDiff ℝ ∞ n := rebuild_smooth hμ.regular
  have hflat : flatOutside n ρ := rebuild_support hw hf (one_le_pow₀ hr) hR
  have hj : C1Close n m η := close_mono (rebuild_close hm hμ hA hε) hclose
  have h₂ : η ≤ 1/(2*C) := (min_le_right _ _).trans (min_le_right _ _)
  have h₃ : η ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hn := jet_bounds hm h₂ hj
  obtain ⟨D,hc⟩ := smooth_coefficient hs hn hflat
  have hgap := hb n D hc (close_mono hj (min_le_left _ _))
  have hleave := hex n D hc (close_mono hj h₃)
  obtain ⟨S,p,E,hS,hg,hk,hu⟩ := controlled_arrival hT hD hμ (rebuild_log f)
    hs hc hn hflat hρ hleave hgap hδ hr hN
  have hv (x : Plane) : ‖force n x-force m x‖ ≤ A*Trace.rate (r^3) := by
    unfold n
    rw [rebuild_force hμ.regular]
    exact hμ.derivative x
  have hu' (x : Plane) : m x ≤ 2*C := (hm.upper x).trans (by linarith)
  obtain ⟨q,hq,hmin,hlay⟩ := transfer_chart hu' hn hc isOpen_interior hk hu hv htransfer
  have hE := hg.lifetime
  have hp : p ∈ interior (S 0) :=
    hg.inclusion 0 ⟨le_rfl,hE.le⟩ E ⟨hE.le,le_rfl⟩ hE (by simp [hg.point])
  rw [hS] at hp hmin hlay
  exact ⟨p,q,hp,hq,hmin,hlay⟩

#print axioms punctured

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
