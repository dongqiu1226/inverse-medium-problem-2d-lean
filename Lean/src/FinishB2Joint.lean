import FinishB2Frame

/-! Joint continuity of the mixed boundary density on the closed
prior. At a diagonal translate the common free chord gives a single
open neighborhood for every metric. Elsewhere the density is read
off the terminal derivative of the normalized launch velocity. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius boundary_continuous)
open Helmholtz.Simple.Rigidity (arc_derivative arcTangent entryRate)
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {n m : Medium} {b R s t : ℝ}

def short (b s t : ℝ) :=
  dist (boundaryPoint b s) (boundaryPoint b t) < 2*(b-1)

theorem short_open (b : ℝ) : IsOpen {p : EndsE | short b p.1 p.2} :=
  isOpen_lt (((boundary_continuous _).comp continuous_fst).dist
    ((boundary_continuous _).comp continuous_snd)) continuous_const

theorem common_parameter (hb : 1 < b) (n m : Medium) (h : short b s t) :
    parameter b n s t = parameter b m s t := by
  have ht : Tendsto (fun u => (u,t)) (𝓝 s) (𝓝 (s,t)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : (fun v => Rigidity.time b n.n v t) =ᶠ[𝓝 s] fun v => Rigidity.time b m.n v t := by
    filter_upwards [ht.eventually ((short_open b).mem_nhds h)] with v hv
    exact (common_strip hb n le_rfl v t hv).trans (common_strip hb m le_rfl v t hv).symm
  exact congrArg Neg.neg he.deriv_eq

theorem common_rate (hb : 1 < b) (n m : Medium) (h : short b s t) :
    rate b n s t = rate b m s t := by
  have ht : Tendsto (fun u => (s,u)) (𝓝 t) (𝓝 (s,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : parameter b n s =ᶠ[𝓝 t] parameter b m s := by
    filter_upwards [ht.eventually ((short_open b).mem_nhds h)] with v hv
    exact common_parameter hb n m hv
  rw [rate,rate,he.deriv_eq]

def launchAtPair (b : ℝ) (n : Medium) (z : EndsE) := Pencil.vel n (B b z)

theorem launch_length (hb : 1 < b) (n : Medium) (s t : ℝ) :
    distance n (boundaryPoint b s) (boundaryPoint b t) = ‖launchAtPair b n (s,t)‖ := by
  rw [distance,initialSpeed,n.exterior _ (by rw [boundary_radius (zero_lt_one.trans hb)]; exact hb.le),
    Real.sqrt_one,one_mul] <;> rfl

theorem parameter_formula (hb : 1 < b) (hr : b < R) (d : SmoothDisk n R)
    (he : boundaryPoint b s ≠ boundaryPoint b t) :
    parameter b n s t = inner ℝ (normalize (launchAtPair b n (s,t))) (arcTangent b s) := by
  have hh := d.arclength_derivative hb hr he
  have hp := (d.between hb hr s t).positive he
  rw [normalize,real_inner_smul_left,← launch_length hb]
  change _ = _ * inner ℝ (velocity n (boundaryPoint b s) (boundaryPoint b t)) _
  rw [hh,inv_mul_cancel_left₀ hp.ne']

def verticalRate (b : ℝ) (n : Medium) (z : EndsE) :=
  -inner ℝ (fderiv ℝ normalize (launchAtPair b n z)
    (fderiv ℝ (Pencil.vel n) (B b z) (0,arcTangent b z.2))) (arcTangent b z.1)

theorem vertical_rate (hb : 1 < b) (hr : b < R) (d : SmoothDisk n R)
    (he : boundaryPoint b s ≠ boundaryPoint b t) :
    rate b n s t = verticalRate b n (s,t) := by
  have hp := (d.between hb hr s t).positive he
  rw [launch_length hb] at hp
  have ha : HasDerivAt (fun u => B b (s,u)) (0,arcTangent b t) t :=
    (hasDerivAt_const t (boundaryPoint b s)).prodMk (arc_derivative (zero_lt_one.trans hb) t)
  have hv := ((d.launch _ (B_open hb hr (s,t))).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t ha
  have hn := ((normalize_diff (norm_pos_iff.mp hp)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t hv
  have ht : Tendsto (fun u => (s,u)) (𝓝 t) (𝓝 (s,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hg : parameter b n s =ᶠ[𝓝 t] fun u =>
      inner ℝ (arcTangent b s) (normalize (launchAtPair b n (s,u))) := by
    filter_upwards [ht.eventually (near_distinct he)] with u hu
    rw [parameter_formula hb hr d hu,real_inner_comm]
  have hw := ((innerSL ℝ (arcTangent b s)).hasFDerivAt.comp_hasDerivAt t hn).congr_of_eventuallyEq hg
  rw [rate,if_neg he,hw.deriv,verticalRate]
  rw [real_inner_comm]
  rfl

theorem rate_joint (h : RegularPolar hs R) (hne : S.Nonempty) (hb : 1 < b) (hr : b < R) :
    Continuous (fun p : Param S × EndsE => rate b (media hs p.1) p.2.1 p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let n := media hs p.1
  by_cases he : boundaryPoint b p.2.1 = boundaryPoint b p.2.2
  · have ht : short b p.2.1 p.2.2 := by
      rw [short,he,dist_self]; exact mul_pos (by norm_num) (sub_pos.mpr hb)
    apply ((rate_touch hb n he).comp (f:=fun q : Param S × EndsE => q.2) continuousAt_snd).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto p).eventually ((short_open b).mem_nhds ht)] with q hq
    exact common_rate hb _ _ hq
  let g : Param S × EndsE → Param S × Joint := fun q => (q.1,B b q.2)
  have hg : Continuous g := continuous_fst.prodMk ((B_smooth b).continuous.comp continuous_snd)
  have hm : g p ∈ (univ : Set (Param S)) ×ˢ Flow.openPairs R :=
    ⟨mem_univ _,B_open hb hr _⟩
  have ho := (isOpen_univ.prod (Flow.open_pairs R)).mem_nhds hm
  have hv : ContinuousAt (fun q : Param S × EndsE => launchAtPair b (media hs q.1) q.2) p :=
    ((Flow.velocity_joint hs hne h.simple).continuousAt ho).comp hg.continuousAt
  have hd : ContinuousAt (fun q : Param S × EndsE =>
      fderiv ℝ (Pencil.vel (media hs q.1)) (B b q.2)) p :=
    ((Flow.velocity_derivative_joint hs hne h.simple).continuousAt ho).comp hg.continuousAt
  have h₀ := ((smooth_disk hs hne p.1 (h.simple p.1)).between hb hr _ _).positive he
  rw [launch_length hb] at h₀
  have hf := (((normalize_diff (norm_pos_iff.mp h₀)).fderiv_right
    (m:=0) (by norm_num)).continuousAt.comp
      (f:=fun q : Param S × EndsE => launchAtPair b (media hs q.1) q.2) hv)
  have hc : Continuous (arcTangent b) := by unfold arcTangent; fun_prop
  have ht : Continuous (fun q : Param S × EndsE => ((0:Plane),arcTangent b q.2.2)) :=
    continuous_const.prodMk (hc.comp continuous_snd.snd)
  have hs' : Continuous (fun q : Param S × EndsE => arcTangent b q.2.1) :=
    hc.comp continuous_snd.fst
  have hR : ContinuousAt (fun q : Param S × EndsE => verticalRate b (media hs q.1) q.2) p :=
    ((hf.clm_apply (hd.clm_apply ht.continuousAt)).inner (𝕜:=ℝ) hs'.continuousAt).neg
  apply hR.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto p).eventually (near_distinct he)] with q hq
  exact vertical_rate hb hr (smooth_disk hs hne q.1 (h.simple q.1)) hq

#print axioms rate_joint
end Helmholtz.Simple.Upper.HalfOrder.Variation
end
