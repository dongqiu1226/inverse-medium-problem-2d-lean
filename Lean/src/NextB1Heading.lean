import NextB1Free

/-! The actual heading satisfies the full geometric hypotheses of
the arclength critical point calculation. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components)
open Helmholtz.Paper.Stationary.Critical (Reaches Segment Heading)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Helmholtz.Simple.OpticalVariation (disk)
open scoped Topology Real ContDiff
set_option maxHeartbeats 480000

variable {n : Medium} {b R r t : ℝ} {x y : Plane} {s : Survey}

private theorem last_distance (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (hv : ValidPair n b y x) {v : ℝ} (hv₃ : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ disk b) (hy : y ∈ disk b) (hp : path n y x v ∈ disk b) :
    OpticalVariation.distance b x y n.n =
      OpticalVariation.distance b x (path n y x v) n.n + v*distance n y x := by
  rw [h.minimum hb.le hR hx hy,h.minimum hb.le hR hx hp,← hv.symmetric,hv.last_part hv₃]
  ring

private theorem endpoints_ne {x y : Plane} (hx : ‖x‖ < b) (hy : ‖y‖ = b) : y ≠ x :=
  fun he => hx.ne ((congrArg norm he.symm).trans hy)

private theorem reaches_point (h : SmoothDisk n R) (hr : 1 < r) (hb : r < b) (hR : b < R)
    (hx : ‖x‖ < r) (hy : ‖y‖ = b) :
    (‖axis n y x‖ = 1 ∧ ∃ d : ℝ, 0 < d ∧ ‖y + d • axis n y x‖ ≤ r) ∧
    ∃ d ∈ Ioo (0:ℝ) (b-1), y + d • axis n y x ∈ disk b ∧
      OpticalVariation.distance b x y n.n =
        OpticalVariation.distance b x (y+d • axis n y x) n.n + d := by
  let d := distance n y x
  have h₁ := hr.trans hb
  have hv : ValidPair n b y x :=
    ⟨smaller h.simple h₁.le hR.le,hy.le,(hx.trans hb).le⟩
  have he : y ≠ x := endpoints_ne (hx.trans hb) hy
  have hd : 0 < d := hv.positive he
  obtain ⟨u,hu,hu',ho⟩ := first_radius (R:=r) (x:=y) (Z:=link n y x) hv.sol (hb.trans_eq hy.symm)
    ((congrArg norm hv.stop).trans_lt hx)
  have hm (v : ℝ) (hv' : v ∈ Icc 0 u) :
      path n y x v = y + (v*d) • axis n y x :=
    hv.free_start he hv'.1 fun p hp => hr.trans_le (ho _ ⟨hp.1,hp.2.trans hv'.2⟩)
  constructor
  · refine ⟨hv.aim_unit he (h₁.le.trans_eq hy.symm),u*d,mul_pos hu.1 hd,?_⟩
    change ‖y + (u*d) • axis n y x‖ ≤ r
    exact (congrArg norm (hm u (right_mem_Icc.mpr hu.1.le)).symm).trans_le hu'.le
  obtain ⟨v,hv₀,hv₁⟩ := exists_between (lt_min hu.1 (div_pos (sub_pos.mpr h₁) hd))
  have hv₂ := lt_min_iff.mp hv₁
  have hv₃ : v ∈ Icc (0:ℝ) 1 := ⟨hv₀.le,(hv₂.1.trans hu.2).le⟩
  have hv₄ : path n y x v ∈ disk b := mem_closedBall_zero_iff.mpr (hv.inside hv₃)
  refine ⟨v*d,⟨mul_pos hv₀ hd,(lt_div_iff₀ hd).mp hv₂.2⟩,?_⟩
  change y + (v*d) • axis n y x ∈ disk b ∧
    OpticalVariation.distance b x y n.n =
      OpticalVariation.distance b x (y+(v*d) • axis n y x) n.n + v*d
  rw [← hm v ⟨hv₀.le,hv₂.1.le⟩]
  refine ⟨hv₄,?_⟩
  have hx' : x ∈ disk b := mem_closedBall_zero_iff.mpr (hx.trans hb).le
  exact last_distance h h₁ hR hv hv₃ hx' (mem_closedBall_zero_iff.mpr hy.le) hv₄

set_option maxHeartbeats 90000 in
theorem SmoothDisk.reaches (h : SmoothDisk n R) (hr : 1 < r) (hb : r < b) (hR : b < R)
    (hx : ‖x‖ < r) (t : ℝ) : Reaches b r t (aim b n x t) ∧
      Segment b n.n x t (aim b n x t) := by
  have ha := reaches_point (y := boundaryPoint b t) h hr hb hR hx
    (Helmholtz.Simple.PhaseLift.Single.boundary_radius (b := b) (zero_lt_one.trans (hr.trans hb)) t)
  simpa only [Reaches,Segment,Paper.Stationary.Critical.flight,aim] using! ha

private theorem view_curve (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (hx : ‖x‖ < b) (Y : ℝ → Plane) (hy : ∀ t, ‖Y t‖ = b) (hdY : Differentiable ℝ Y) :
    Differentiable ℝ (fun t => axis n (Y t) x) ∧
    Differentiable ℝ (fun t => OpticalVariation.distance b x (Y t) n.n) := by
  have hv : Differentiable ℝ (fun t => Boundary.velocity n (Y t) x) := by
    intro t
    have hp : (Y t,x) ∈ Flow.openPairs R :=
      ⟨mem_ball_zero_iff.mpr ((hy t).trans_lt hR),
        mem_ball_zero_iff.mpr (hx.trans hR)⟩
    have hcomp := ((h.launch (Y t,x) hp).differentiableAt (by norm_num)).comp (f := fun s => (Y s,x)) t
      ((hdY t).prodMk (differentiableAt_const x))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using! hcomp
  have hp (t : ℝ) : ValidPair n b (Y t) x :=
    ⟨smaller h.simple hb.le hR.le,(hy t).le,hx.le⟩
  have hd (t : ℝ) : 0 < distance n (Y t) x :=
    (hp t).positive (endpoints_ne hx (hy t))
  have he (t : ℝ) : distance n (Y t) x = ‖Boundary.velocity n (Y t) x‖ := by
    rw [distance,initialSpeed,n.exterior _ (hb.le.trans_eq (hy t).symm),
      Real.sqrt_one,one_mul]
  have hc : Differentiable ℝ (fun t => distance n (Y t) x) := by
    rw [show (fun t => distance n (Y t) x) = _ from funext he]
    exact hv.norm ℝ (fun t => norm_pos_iff.mp ((hd t).trans_eq (he t)))
  have hm : (fun t => OpticalVariation.distance b x (Y t) n.n) =
      fun t => distance n (Y t) x := by
    funext t
    exact (h.minimum hb.le hR (mem_closedBall_zero_iff.mpr hx.le)
      (mem_closedBall_zero_iff.mpr (hy t).le)).trans (hp t).symmetric.symm
  rw [hm]
  unfold axis
  exact ⟨(hc.inv (fun t => (hd t).ne')).smul hv,hc⟩

set_option maxHeartbeats 90000 in
theorem SmoothDisk.view (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (hx : ‖x‖ < b) : Differentiable ℝ (aim b n x) ∧
      Differentiable ℝ (Paper.Stationary.Critical.flight b n.n x) := by
  have h₀ := zero_lt_one.trans hb
  have hy : Differentiable ℝ (boundaryPoint b) :=
    fun t => (Rigidity.arc_derivative h₀ t).differentiableAt
  have ha := view_curve h hb hR hx (boundaryPoint b)
    (Helmholtz.Simple.PhaseLift.Single.boundary_radius (b := b) h₀) hy
  simpa only [aim,Paper.Stationary.Critical.flight] using! ha

theorem Physical.heading (h : Physical s R) (hd : SmoothDisk n R)
    (hr : 1 < r) (hb : r < s.b) :
    Heading (s.model n) s.b r n.n (aim s.b n) := by
  refine ⟨collar _ _,?_⟩
  intro x hx
  have hx' := mem_ball_zero_iff.mp hx
  obtain ⟨ha,hf⟩ := hd.view (hr.trans hb) h.radius (hx'.trans hb)
  refine ⟨rfl,hf,ha,?_⟩
  intro t
  obtain ⟨hu,hv⟩ := hd.reaches hr hb h.radius hx' t
  refine ⟨hu,hv,?_⟩
  change s.cosine n x t = _
  rw [h.cosine,guardCos_eq (hx'.trans hb)]
  rfl

#print axioms SmoothDisk.reaches
#print axioms Physical.heading
end Helmholtz.Simple.Upper.Incoming.Boundary
end
