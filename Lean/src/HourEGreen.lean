import HourESommerfeld

/-! Construct the point Green field from the free pole and a compact
source for the same outgoing resolvent as the plane-wave problem.
The observation is a kernel on the plane, hence periodicity in the
source angle requires no measurable choice in the angular variable. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane Medium)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.Paper.WKB (TwoOrders freesource)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius GreenKernel)
open Helmholtz.Direct.Comparison (defect InUnit zeroTest)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Optimality.AngularParity.Disk.Wide (pointSourcesE)
set_option maxHeartbeats 2500000

variable {H : Helmholtz.Radial.Profile} {k : ℝ} {n : Medium} {y : Plane}
  {S : Set Medium} {u w : Wave}

theorem pointDefectE (h : TwoOrders H) (hn : Medium) (hk : 0 < k) (hy : 1 < ‖y‖) :
    InUnit (defect hn.n k (freesource H y k)) ∧
      Continuous (defect hn.n k (freesource H y k)) := by
  have h₀ : InUnit (defect hn.n k (freesource H y k)) := by
    intro x hx
    simp [defect,hn.exterior x hx]
  refine ⟨h₀,continuous_iff_continuousAt.mpr ?_⟩
  intro x
  by_cases hx : x = y
  · subst x
    have he : defect hn.n k (freesource H y k) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt (x:=y) (lt_mem_nhds hy)] with z hz
      exact h₀ z (le_of_lt hz)
    exact continuousAt_const.congr he.symm
  have hd := (freesourceE_deriv h hk (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).1
  exact (continuousAt_const.mul
    ((Complex.continuous_ofReal.comp hn.cont).continuousAt.sub continuousAt_const)).mul
      hd.continuousAt

theorem poleCorrectionE (c : ClassicalFacts H) (h : TwoOrders H)
    (hn : ContDiff ℝ 1 n.n) (hk : 0 < k) (hy : 1 < ‖y‖) :
    ∃ u : Wave, Continuous u ∧ rawForced k n.n u (defect n.n k (freesource H y k)) ∧
      radiates (1/k) u := by
  let F := defect n.n k (freesource H y k)
  obtain ⟨hs,hc⟩ := pointDefectE h n hk hy
  have hi := hs.square hc
  obtain ⟨R,hR⟩ := c.solvable n.n hn n.pos
    (fun x hx => n.exterior x (by linarith)) k hk
  obtain ⟨u,g,hu,hg,_⟩ := hR (hi.toLp F)
  have he : g =ᵐ[volume] F := by
    filter_upwards [hg,hi.coeFn_toLp] with z hz hw
    by_cases h₁ : z ∈ ball 8
    · rw [hz,indicator_of_mem h₁]
      exact hw
    rw [hz,indicator_of_notMem h₁]
    exact (hs z (by have hh := mt mem_ball.mpr h₁; linarith)).symm
  refine ⟨u,hu.continuousU,?_,hu.outgoing⟩
  intro φ hd ht
  have hh : zeroTest (fun x => u x * (-lap φ x - (k:ℂ)^2*(n.n x:ℂ)*φ x) - g x*φ x) :=
    hu.weak φ hd ht
  apply hh.change
  filter_upwards [he] with x hx
  rw [hx]

theorem radiatingE_sum {h : ℝ} (hu : radiates h u) (hw : radiates h w) :
    radiates h (u+w) := by
  have he : radial h (u+w) =ᶠ[Bornology.cobounded Plane]
      fun x => radial h u x + radial h w x := by
    filter_upwards [hu.1,hw.1] with x hx hy
    have hd : fderiv ℝ (u+w) x = fderiv ℝ u x + fderiv ℝ w x :=
      (hx.hasFDerivAt.add hy.hasFDerivAt).fderiv
    rw [radial,hd,ContinuousLinearMap.add_apply,Pi.add_apply,radial,radial]
    ring
  have hlim := hu.2.add hw.2
  rw [add_zero] at hlim
  exact ⟨(hu.1.and hw.1).mono (fun _ hh => hh.1.add hh.2),hlim.congr' he.symm⟩

theorem pointEquationE (hk : 0 < k) {L : Wave → ℂ}
    (hu : rawForced k n.n u (defect n.n k w)) (hw : equation (1/k) 1 w L) :
    equation (1/k) n.n (u+w) L := by
  intro φ hd hs
  let f := fun x => u x * (-lap φ x - (k:ℂ)^2*(n.n x:ℂ)*φ x) - defect n.n k w x*φ x
  have hf : zeroTest f := hu φ hd hs
  have hh := hf.scale (((1/k:ℝ):ℂ)^2)
  obtain ⟨hi,he⟩ := hw φ hd hs
  have hid : (fun x => (u+w) x * testAction (1/k) n.n φ x) =
      fun x => (((1/k:ℝ):ℂ)^2)*f x + w x * testAction (1/k) 1 φ x := by
    funext x
    have hn' : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    simp only [f,testAction,defect,Pi.add_apply,Pi.one_apply,Complex.ofReal_one]
    push_cast
    field_simp
    <;> ring
  rw [hid]
  exact ⟨hh.1.add hi,by rw [integral_add hh.1 hi,hh.2,he,zero_add]⟩

/-- Only exterior poles and positive frequencies occur in the survey.
At other arguments keep the free field. -/
def chosenGreenE (c : ClassicalFacts H) (h : TwoOrders H) : GreenKernel := by
  classical
  exact fun n k x y =>
    let w := freesource H y k
    if ht : ContDiff ℝ 1 n.n ∧ 0 < k ∧ 1 < ‖y‖ then
      (Classical.choose (poleCorrectionE c h (n:=n) ht.1 ht.2.1 ht.2.2) x + w x) /
        (Real.sqrt k:ℂ)
    else w x / (Real.sqrt k:ℂ)

def canonicalObservationE (c : ClassicalFacts H) (h : TwoOrders H) (o : Observation) :=
  {o with green := chosenGreenE c h}

theorem canonicalFieldE (c : ClassicalFacts H) (h : TwoOrders H) (s : Survey) (o : Observation)
    (hn : ContDiff ℝ 1 n.n) (hk : 0 < k) (t : ℝ) :
    let u := pointField s (canonicalObservationE c h o) n k t
    equation (1/k) n.n u (pointMass s k t) ∧ radiates (1/k) u ∧
      Continuous (u-freesource H (boundaryPoint s.b t) k) := by
  let y := boundaryPoint s.b t
  have hy : 1 < ‖y‖ := by
    rw [show y = boundaryPoint s.b t from rfl,boundary_radius (zero_lt_one.trans (s.hd.trans s.hb))]
    exact s.hd.trans s.hb
  have h₀ := poleCorrectionE c h hn hk hy
  let u := Classical.choose h₀
  obtain ⟨hc,he,hr⟩ := Classical.choose_spec h₀
  have hp : pointField s (canonicalObservationE c h o) n k t = u + freesource H y k := by
    funext x
    have ht : ContDiff ℝ 1 n.n ∧ 0 < k ∧ 1 < ‖y‖ := ⟨hn,hk,hy⟩
    have hsq : (Real.sqrt k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'
    change (Real.sqrt k:ℂ) * chosenGreenE c h n k x y = u x + freesource H y k x
    simp only [chosenGreenE,dif_pos ht]
    exact mul_div_cancel₀ _ hsq
  dsimp only
  rw [hp]
  refine ⟨pointEquationE hk he (freePointE c s hk t),radiatingE_sum hr (freeRadiatesE h hk y),?_⟩
  change Continuous ((u+freesource H y k)-freesource H y k)
  rw [add_sub_cancel_right]
  exact hc

theorem canonicalContinuousE (c : ClassicalFacts H) (h : TwoOrders H) (s : Survey)
    (o : Observation) (hn : ContDiff ℝ 1 n.n) (hk : 0 < k) (t : ℝ) :
    Continuous (pointField s (canonicalObservationE c h o) n k t -
      freesource H (boundaryPoint s.b t) k) :=
  (canonicalFieldE c h s o hn hk t).2.2

theorem canonicalSourcesE (c : ClassicalFacts H) (h : TwoOrders H)
    (s : Survey) (o : Observation) (hs : ∀ n ∈ S, ContDiff ℝ 1 n.n) (hk : 0 < k) :
    pointSourcesE H s (canonicalObservationE c h o) S k := by
  refine ⟨fun t => freesource H (boundaryPoint s.b t) k, fun t =>
    ⟨freePointE c s hk t, freeRadiatesE h hk _, Eventually.of_forall (freeKernelE H s k t),?_⟩⟩
  intro n hn
  exact canonicalFieldE c h s o (hs n hn) hk t

end Helmholtz.Simple.Upper
end
