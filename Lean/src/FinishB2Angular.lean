import FinishB2Implicit

/-! The angular derivative of the map from arclength to the
initial unit Euclidean direction does not vanish. A zero of that
derivative would identify a boundary tangent with a ray tangent. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Helmholtz.Simple.Rigidity (arcTangent arc_derivative)
open Helmholtz.Convexity (components)
open Helmholtz.P1S5Prior
open Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3000000

variable {b R t : ℝ} {x : Plane} {n : Medium} {S : Set Medium} {p : Face}

def normalize (w : Plane) := ‖w‖⁻¹ • w
def toArc (b : ℝ) (p : Face) := (p.1,boundaryPoint b p.2)
def start (b : ℝ) (n : Medium) (p : Face) := velocity n p.1 (boundaryPoint b p.2)
def view (b : ℝ) (n : Medium) := normalize ∘ start b n
def optical (b : ℝ) (n : Medium) (p : Face) := Boundary.axis n p.1 (boundaryPoint b p.2)

theorem normalize_scale {c : ℝ} (hc : 0 < c) (v : Plane) :
    normalize (c • v) = normalize v := by
  rw [normalize,normalize,norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul,
    mul_inv_rev,mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]

theorem normalize_diff {v : Plane} (hv : v ≠ 0) : ContDiffAt ℝ 4 normalize v :=
  (((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id)

theorem interior_pair (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖p.1‖ < b) :
    ValidPair n b p.1 (boundaryPoint b p.2) ∧ p.1 ≠ boundaryPoint b p.2 := by
  have he := boundary_radius (zero_lt_one.trans hb) p.2
  exact ⟨⟨hd,hx.le,he.le⟩,fun h => hx.ne ((congrArg norm h).trans he)⟩

theorem start_ne (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖p.1‖ < b) :
    start b n p ≠ 0 := by
  obtain ⟨hp,he⟩ := interior_pair hb hd hx
  intro hz
  have hh := hp.positive he
  change 0 < Real.sqrt (n.n p.1) * ‖start b n p‖ at hh
  simpa [hz] using hh

theorem view_optical (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖p.1‖ < b) :
    view b n p = normalize (optical b n p) := by
  obtain ⟨hp,he⟩ := interior_pair hb hd hx
  exact (normalize_scale (inv_pos.mpr (hp.positive he)) _).symm

theorem start_open (hb : 1 < b) (hR : b < R) (hx : ‖p.1‖ < b) :
    toArc b p ∈ Flow.openPairs R :=
  ⟨mem_ball_zero_iff.mpr (hx.trans hR),
    mem_ball_zero_iff.mpr ((boundary_radius (zero_lt_one.trans hb) _).trans_lt hR)⟩

theorem start_diff (hb : 1 < b) (hR : b < R) (d : SmoothDisk n R) (hx : ‖p.1‖ < b) :
    DifferentiableAt ℝ (start b n) p :=
  ((d.launch _ (start_open hb hR hx)).differentiableAt (by norm_num)).comp p
    (differentiableAt_fst.prodMk
      ((arc_derivative (zero_lt_one.trans hb) _).differentiableAt.comp p differentiableAt_snd))

theorem view_diff (hb : 1 < b) (hR : b < R) (d : SmoothDisk n R) (hx : ‖p.1‖ < b) :
    DifferentiableAt ℝ (view b n) p :=
  ((normalize_diff (start_ne hb (smaller d.simple hb.le hR.le) hx)).differentiableAt
    (by norm_num)).comp p (start_diff hb hR d hx)

theorem transverse_view (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (hb : 1 < b) (hR : b < R) (hd : SimpleDisc (media hs a) R) (hx : ‖x‖ < b)
    (t : ℝ) : col (view b (media hs a)) (x,t) up ≠ 0 := by
  let n := media hs a
  let y := boundaryPoint b t
  let W := fun r => start b n (x,r)
  let G := fun r => view b n (x,r)
  let E := fun w => Flow.expMap hs a (x,w)
  have hE : Differentiable ℝ E :=
    ((Flow.exp_three hs hne a).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hr := smaller hd hb.le hR.le
  have d := smooth_disk hs hne a hd
  have hv (r : ℝ) : ValidPair n b x (boundaryPoint b r) :=
    (interior_pair (p:=(x,r)) hb hr hx).1
  have he : x ≠ y := (interior_pair (p:=(x,t)) hb hr hx).2
  have hw (r : ℝ) : W r ≠ 0 := start_ne (p:=(x,r)) hb hr hx
  have hw' : DifferentiableAt ℝ W t :=
    (start_diff (p:=(x,t)) hb hR d hx).comp t
      ((hasDerivAt_const t x).differentiableAt.prodMk differentiableAt_id)
  have hn := (hw'.norm ℝ (hw t)).hasDerivAt
  have hu : HasDerivAt G (col (view b n) (x,t) up) t :=
    (view_diff (p:=(x,t)) hb hR d hx).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  intro hz
  rw [hz] at hu
  let c := deriv (fun r => ‖W r‖) t
  have hh : HasDerivAt W (c • G t) t := by
    have hh' := hn.smul hu
    simp only [smul_zero,add_zero,zero_add] at hh'
    apply hh'.congr_of_eventuallyEq
    filter_upwards with r
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr (hw r)) (W r)).symm
  have ht : HasDerivAt (boundaryPoint b) (fderiv ℝ E (W t) (c • G t)) t := by
    apply ((hE _).hasFDerivAt.comp_hasDerivAt t hh).congr_of_eventuallyEq
    filter_upwards with r
    exact (Flow.evaluated hs a (hv r)).symm
  have hrad : HasDerivAt (path n x y) (fderiv ℝ E (W t) (W t)) 1 := by
    have hs' : HasDerivAt (fun r : ℝ => r • W t) (W t) 1 := by
      simpa using ((hasDerivAt_id' (1:ℝ)).smul_const (W t))
    have hg := (hE ((1:ℝ) • W t)).hasFDerivAt.comp_hasDerivAt 1 hs'
    rw [one_smul] at hg
    apply hg.congr_of_eventuallyEq
    filter_upwards with r
    change (link n x y r).1 = Flow.expMap hs a (x,r • W t)
    rw [Flow.scaled]
    have hc := canonical_solution hs a x (W t)
    have hd' := phase_uniqueness hd.2.1 (hv t).sol.2 hc.2 ((hv t).sol.1.trans hc.1.symm)
    rw [hd']
  have hy := boundary_radius (zero_lt_one.trans hb) t
  have hg := no_tangent hb hd.2.1 (hv t).sol hx.le
    ((congrArg norm (hv t).connected.2).trans_le hy.le)
    (he.trans_eq (hv t).connected.2.symm) (t:=1) ((congrArg norm (hv t).connected.2).trans hy)
  rw [(hv t).connected.2] at hg
  have ht' := (arc_derivative (zero_lt_one.trans hb) t).unique ht
  have hs' := hrad.unique (components (hv t).sol 1).1
  apply arc_not_radial b t hg (c*‖W t‖⁻¹)
  rw [ht',← hs',← map_smul,mul_smul] <;> rfl

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
