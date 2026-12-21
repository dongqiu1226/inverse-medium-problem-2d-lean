import NextB1Flow

/-! Invert velocity shooting at each pair of interior endpoints.
No regularity of a previously selected two-point solution is used.
The inverse given by the IFT agrees with the total choice by the
simple-disk uniqueness and the no-return lemma. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Flow
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution components)
open Helmholtz.P1S5Polar (Joint)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 3000000

variable {S : Set Medium} {b : ℝ} {n : Medium} {x y : Plane} {p : Joint}

def openPairs (b : ℝ) : Set Joint := ball 0 b ×ˢ ball 0 b

theorem open_pairs (b : ℝ) : IsOpen (openPairs b) := isOpen_ball.prod isOpen_ball

theorem valid (hd : SimpleDisc n b) (hp : p ∈ openPairs b) :
    ValidPair n b p.1 p.2 :=
  ⟨hd,(mem_ball_zero_iff.mp hp.1).le,(mem_ball_zero_iff.mp hp.2).le⟩

theorem velocity_three (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (hd : SimpleDisc (media hs a) b) (hp : p ∈ openPairs b) :
    ContDiffAt ℝ 3 (Function.uncurry (velocity (media hs a))) p := by
  let V := Function.uncurry (velocity (media hs a))
  let E := expMap hs a
  let R : Joint × Plane → Plane := fun q => E (q.1.1,q.2) - q.1.2
  have hE : ContDiff ℝ 3 E := exp_three hs hne a
  have hR : ContDiffAt ℝ 3 R (p,V p) :=
    ((hE.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)).contDiffAt
  have hn : (3:ℕ∞ω) ≠ 0 := by norm_num
  have hv := valid hd hp
  have hz : R (p,V p) = 0 := sub_eq_zero.mpr (evaluated hs a hv)
  let L := fderiv ℝ (fun w => E (p.1,w)) (V p)
  have hb : Function.Bijective L := exp_singular_free hs a hv
  have hL : HasFDerivAt (fun w => E (p.1,w)) L (V p) :=
    ((hE.comp (contDiff_const.prodMk contDiff_id)).differentiable hn _).hasFDerivAt
  have hw := (hR.differentiableAt hn).hasFDerivAt.comp (V p)
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) p (V p))
  have hi : (fderiv ℝ R (p,V p) ∘L ContinuousLinearMap.inr ℝ Joint Plane).IsInvertible :=
    ⟨(LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv,
      (hL.sub_const p.2).unique hw⟩
  let f := hR.implicitFunction hn hi
  apply (hR.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
  filter_upwards [(open_pairs b).mem_nhds hp,hR.eventually_apply_implicitFunction hn hi]
    with q hq he
  have he' : E (q.1,f q) = q.2 := sub_eq_zero.mp (he.trans hz)
  have hq' := (valid hd hq).eq (canonical_solution hs a q.1 (f q)) he'
  change velocity (media hs a) q.1 q.2 = f q
  rw [velocity,hq',(canonical_solution hs a _ _).1]

theorem path_three_at (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (hd : SimpleDisc (media hs a) b) {q : Joint × ℝ} (hp : q.1 ∈ openPairs b) :
    ContDiffAt ℝ 3 (fun w : Joint × ℝ => path (media hs a) w.1.1 w.1.2 w.2) q := by
  let V := Function.uncurry (velocity (media hs a))
  have hv := velocity_three hs hne a hd hp
  have he : ContDiffAt ℝ 3 (fun w : Joint × ℝ =>
      expMap hs a (w.1.1,w.2 • V w.1)) q :=
    (exp_three hs hne a).contDiffAt.comp q
      ((contDiffAt_fst.comp q contDiffAt_fst).prodMk
        (contDiffAt_snd.smul (hv.comp q contDiffAt_fst)))
  apply he.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto q).eventually ((open_pairs b).mem_nhds hp)]
    with w hw
  have hw' := valid hd hw
  rw [scaled,path,hw'.eq (canonical_solution hs a w.1.1 (V w.1)) (evaluated hs a hw')]

theorem distance_three (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (hd : SimpleDisc (media hs a) b) (hp : p ∈ openPairs b) (he : p.1 ≠ p.2) :
    ContDiffAt ℝ 3 (Function.uncurry (distance (media hs a))) p := by
  have hv := velocity_three hs hne a hd hp
  have hv₀ : velocity (media hs a) p.1 p.2 ≠ 0 := by
    intro h
    have hh := (valid hd hp).positive he
    rw [distance,initialSpeed,h,norm_zero,mul_zero] at hh
    exact lt_irrefl _ hh
  have hc : ContDiff ℝ 3 (media hs a).n :=
    (media_spec hs a).2.2.1.of_le (by norm_num)
  exact ((hc.sqrt (fun x => ((media hs a).pos x).ne')).comp contDiff_fst).contDiffAt.mul
    (hv.norm ℝ hv₀)

#print axioms velocity_three
#print axioms path_three_at
#print axioms distance_three
end Helmholtz.Simple.Upper.Incoming.Boundary.Flow
end
