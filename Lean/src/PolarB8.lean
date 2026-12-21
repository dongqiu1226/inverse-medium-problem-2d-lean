import MeasureB8
import NextB1Survey
import CnAxisCoordinates
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.PolarB8
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution)
open Helmholtz.WFB1.Jacobi (Path FieldAt)
open Helmholtz.WFB1.Rays (gauss)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.Rigidity (arc_distinct arc_period circulation)
open Helmholtz.Concentration.Shortening.Rounding.Trace (axisMap axes_area)
open MeasureB8 (openTimes fibre_restrict)
open scoped Topology Real ContDiff ENNReal unitInterval
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

def window : Set ℝ := Ioc 0 (2*π)
def chart (d : ℝ → ℝ) : Set Fan := openTimes d ∩ (window ×ˢ (univ : Set ℝ))
def xy (Z : ℝ → Orbit) (p : Fan) : Plane := (Z p.1 p.2).1
def frame : Fan ≃ᵐ Plane := axisMap (LinearIsometryEquiv.refl ℝ Plane)

theorem radial_one (θ : ℝ) : radial θ = boundaryPoint 1 θ := by
  simpa only [one_smul,div_one] using position_eq 1 θ

theorem radial_inj : InjOn radial window := by
  have sep (p q : ℝ) (hp : p ∈ window) (hq : q ∈ window) (h : p < q) :
      radial p ≠ radial q := by
    have ht : q-p ∈ Ioo (0:ℝ) (circulation 1) :=
      ⟨sub_pos.mpr h,by rw [circulation,mul_one]; exact (sub_lt_self _ hp.1).trans_le hq.2⟩
    have hn := arc_distinct one_pos ht p
    rw [show p+(q-p) = q by ring] at hn
    rw [radial_one,radial_one]
    exact hn
  intro p hp q hq he
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim (sep p q hp hq h he)
  · exact h
  exact False.elim (sep q p hq hp h he.symm)

theorem radial_onto {v : Plane} (hv : ‖v‖ = 1) :
    ∃ θ ∈ window, radial θ = v := by
  obtain ⟨⟨hl,hr⟩,he⟩ := angle_spec hv
  rcases hl.eq_or_lt with h|h
  · refine ⟨2*π,⟨by positivity,le_rfl⟩,?_⟩
    rw [← h] at he
    have hp := arc_period one_pos 0
    rw [zero_add,circulation,mul_one] at hp
    exact (radial_one _).trans (hp.trans ((radial_one _).symm.trans he))
  exact ⟨angle v,⟨h,hr.le⟩,he⟩

theorem oriented_inj (n : Medium) (x : Plane) (e : Bool) :
    InjOn (orientedV n x e) window := by
  intro p hp q hq he
  have hv : opticalV n x p = opticalV n x q := by
    cases e <;> simpa [orientedV] using he
  apply radial_inj hp hq
  have he' := congrArg (fun v : Plane => Real.sqrt (n.n x) • v) hv
  simpa only [opticalV,smul_inv_smul₀ (Real.sqrt_pos.mpr (n.pos x)).ne'] using he'

theorem oriented_onto {n : Medium} {x v : Plane} (e : Bool)
    (hv : initialSpeed n x v = 1) : ∃ θ ∈ window, orientedV n x e θ = v := by
  let r := Real.sqrt (n.n x)
  have hr : 0 < r := Real.sqrt_pos.mpr (n.pos x)
  have aux (w : Plane) (hw : r * ‖w‖ = 1) : ∃ θ ∈ window, opticalV n x θ = w := by
    have hu : ‖r • w‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hw]
    obtain ⟨θ,hθ,he⟩ := radial_onto hu
    refine ⟨θ,hθ,?_⟩
    change r⁻¹ • radial θ = w
    rw [he,inv_smul_smul₀ hr.ne']
  cases e
  · obtain ⟨θ,hθ,he⟩ := aux (-v) (by rw [norm_neg]; exact hv)
    exact ⟨θ,hθ,by simp [orientedV,he]⟩
  obtain ⟨θ,hθ,he⟩ := aux v hv
  exact ⟨θ,hθ,by simp [orientedV,he]⟩

variable {n : Medium} {b : ℝ} {x : Plane} {e : Bool} {Z : ℝ → Orbit} {d : ℝ → ℝ}

theorem polar_bijective (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖x‖ < b)
    (hz : ∀ θ, solution n x (orientedV n x e θ) (Z θ))
    (ht : ∀ θ, 0 < d θ ∧ ‖(Z θ (d θ)).1‖ = b ∧
      ∀ u ∈ Ioo 0 (d θ), ‖(Z θ u).1‖ < b) :
    InjOn (xy Z) (chart d) ∧
      xy Z '' chart d = ball (0:Plane) b \ {x} := by
  have trace (θ : ℝ) := traceRay_unique hd.2.1 (hz θ)
  have recover (p : Fan) (hp : p ∈ chart d) :
      axis n x (xy Z p) = orientedV n x e p.1 ∧ distance n x (xy Z p) = p.2 ∧
        xy Z p ∈ ball (0:Plane) b \ {x} := by
    have hi : ‖xy Z p‖ < b := (ht p.1).2.2 p.2 hp.1
    have hshot := orientedShot hb hd hx e p.1
    have hspeed := orientedV_unit n x e p.1
    have hy : ‖(traceRay n x (orientedV n x e p.1) p.2).1‖ ≤ b := by
      rw [trace]; exact hi.le
    have he := hshot.nonconstant hp.1.1 hy
    have ha := hshot.axis_to hspeed hp.1.1 hy
    rw [trace] at ha he
    refine ⟨ha,?_,mem_ball_zero_iff.mpr hi,he.symm⟩
    have hpair : ValidPair n b x (xy Z p) := ⟨hd,hx.le,hi.le⟩
    have hlink := hpair.eq (scale_orbit (hz p.1) p.2) (by simp [rescaleOrbit,xy])
    rw [distance,velocity,hlink,rescaleOrbit,mul_zero,(hz p.1).1,initialSpeed,
      norm_smul,Real.norm_eq_abs,abs_of_pos hp.1.1,mul_left_comm]
    change p.2 * initialSpeed n x (orientedV n x e p.1) = p.2
    rw [hspeed,mul_one]
  constructor
  · intro p hp q hq he
    obtain ⟨ha,hdp,_⟩ := recover p hp
    obtain ⟨ha',hdq,_⟩ := recover q hq
    rw [he] at ha hdp
    exact Prod.ext (oriented_inj n x e hp.2.1 hq.2.1 (ha.symm.trans ha')) (hdp.symm.trans hdq)
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact (recover p hp).2.2
  intro y hy
  have hi := mem_ball_zero_iff.mp hy.1
  have he : x ≠ y := Ne.symm (show y ≠ x from hy.2)
  have pair : ValidPair n b x y := ⟨hd,hx.le,hi.le⟩
  obtain ⟨θ,hθ,ha⟩ := oriented_onto e (pair.axis_unit he)
  have hit : (Z θ (distance n x y)).1 = y := by
    rw [← trace θ,ha,pair.axis_path he]
  have hshot := orientedShot hb hd hx e θ
  have hde : d θ = exitAt b n x (orientedV n x e θ) := by
    have hh := (ht θ).2.1
    rw [← trace θ] at hh
    exact le_antisymm (le_of_not_gt fun h => (hshot.after h).ne hh.symm)
      (le_of_not_gt fun h => (hshot.before (ht θ).1 h).ne hh)
  have hlt : distance n x y < d θ := by
    rw [hde,hshot.lt_iff (pair.positive he),trace,hit]
    exact hi
  exact ⟨(θ,distance n x y),⟨⟨pair.positive he,hlt⟩,hθ,mem_univ _⟩,hit⟩

/-- The classical differential formula only concerns one geodesic, one
positive time and its scalar Jacobi field. The determinant is taken in
Cartesian coordinates. There is no global injectivity or area hypothesis. -/
def LocalJacobian : Prop :=
  ∀ (n : Medium), ContDiff ℝ 4 n.n →
    ∀ (x : Plane) (e : Bool) (Z : ℝ → Orbit),
    (∀ θ, solution n x (orientedV n x e θ) (Z θ)) →
    ∀ (θ t : ℝ), 0 < t → ∀ (K : Path) (J : ℝ),
      (∀ s : I, K s = gauss n (Z θ (t*s)).1) → FieldAt t K J →
      DifferentiableAt ℝ (frame.symm ∘ xy Z) (θ,t) ∧
      |(fderiv ℝ (frame.symm ∘ xy Z) (θ,t)).det| = |J| / n.n (Z θ t).1

theorem volume_chart (hm : Measurable d) :
    rayVolume.restrict (raysTo d) = volume.restrict (chart d) := by
  have ho : MeasurableSet (openTimes d) :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hm.comp measurable_fst))
  have he : rayVolume.restrict (raysTo d) = rayVolume.restrict (openTimes d) := by
    apply fibre_restrict circle (domain_measurable hm) ho
    intro θ
    change Ioc (0:ℝ) (d θ) =ᵐ[volume] Ioo 0 (d θ)
    exact Ioc_ae_eq_Icc.trans Ioo_ae_eq_Icc.symm
  rw [he]
  have hr : rayVolume = (volume : Measure Fan).restrict (window ×ˢ (univ : Set ℝ)) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]; rfl
  rw [hr,Measure.restrict_restrict ho]; rfl

theorem area {Y : Fan → Plane} {S : Set Fan} {w : Fan → ℝ}
    (hm : MeasurableSet S) (hY : Measurable Y) (hi : InjOn Y S)
    (him : Y '' S = ball (0:Plane) b \ {x})
    (hd : ∀ p ∈ S, DifferentiableAt ℝ (frame.symm ∘ Y) p ∧
      |(fderiv ℝ (frame.symm ∘ Y) p).det| = w p) :
    Measure.map Y ((volume.restrict S).withDensity (fun p => ENNReal.ofReal (w p))) =
      diskArea b := by
  let f := frame.symm ∘ Y
  let T := ball (0:Plane) b \ {x}
  have hT : MeasurableSet T := measurableSet_ball.diff (measurableSet_singleton _)
  have he : MeasurePreserving frame volume volume :=
    axes_area (LinearIsometryEquiv.refl ℝ Plane)
  have hf : Measurable f := frame.symm.measurable.comp hY
  have hfi : InjOn f S := by
    intro p hp q hq h
    exact hi hp hq (frame.symm.injective h)
  have him' : f '' S = frame ⁻¹' T := by
    change (frame.symm ∘ Y) '' S = frame ⁻¹' (ball (0:Plane) b \ {x})
    rw [image_comp,him]
    ext p
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact show frame (frame.symm y) ∈ T from by rwa [frame.apply_symm_apply]
    intro hp
    exact ⟨frame p,hp,frame.symm_apply_apply p⟩
  have hdet : ∀ p ∈ S, HasFDerivWithinAt f (fderiv ℝ f p) S p :=
    fun p hp => (hd p hp).1.hasFDerivAt.hasFDerivWithinAt
  have hcv := map_withDensity_abs_det_fderiv_eq_addHaar volume hm.nullMeasurableSet hdet hfi
  have hden : (fun p => ENNReal.ofReal (w p)) =ᵐ[volume.restrict S]
      fun p => ENNReal.ofReal |(fderiv ℝ f p).det| := by
    filter_upwards [ae_restrict_mem hm] with p hp
    exact congrArg ENNReal.ofReal (hd p hp).2.symm
  have hcomp : Y = frame ∘ f := by funext p; simp [f]
  have hnull : T =ᵐ[volume] ball (0:Plane) b := by
    filter_upwards [Measure.ae_ne volume x] with y hy
    exact propext ⟨fun h => h.1,fun h => ⟨h,hy⟩⟩
  rw [withDensity_congr_ae hden,hcomp,← Measure.map_map frame.measurable hf,hcv,him',
    ← Measure.restrict_map frame.measurable hT,he.map_eq,Measure.restrict_congr_set hnull] <;> rfl

theorem from_local_jacobian (jac : LocalJacobian) (sign : JacobiSignFormula) :
    PolarJacobiFormula := by
  intro n b hb hd hn x hx e Z d j hz ht hm hY _ hfield
  have ho : MeasurableSet (openTimes d) :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hm.comp measurable_fst))
  have hc : MeasurableSet (chart d) := ho.inter (measurableSet_Ioc.prod MeasurableSet.univ)
  obtain ⟨hi,him⟩ := polar_bijective hb hd hx hz ht
  rw [volume_chart hm]
  refine area (Y := xy Z) (w := fun p => j (xy Z p) / n.n (xy Z p)) hc hY hi him ?_
  rintro ⟨θ,t⟩ hp
  have ht' : t ∈ Ioo 0 (d θ) := hp.1
  obtain ⟨K,hK,hj⟩ := hfield θ t ⟨ht'.1,ht'.2.le⟩
  obtain ⟨hdf,hdet⟩ := jac n hn x e Z hz θ t ht'.1 K _ hK hj
  have hs : initialSpeed n x (t • orientedV n x e θ) = t := by
    rw [initialSpeed,norm_smul,Real.norm_eq_abs,abs_of_pos ht'.1,mul_left_comm]
    change t * initialSpeed n x (orientedV n x e θ) = t
    rw [orientedV_unit,mul_one]
  have hpos : 0 < j (Z θ t).1 := by
    refine sign n b hb hd hn x _ _ (scale_orbit (hz θ) t) ?_ K _ hK ?_
    · intro r hr
      change ‖(Z θ (t*r)).1‖ ≤ b
      rcases hr.1.eq_or_lt with he|hr'
      · rw [← he,mul_zero,(hz θ).1]
        exact hx.le
      exact ((ht θ).2.2 (t*r) ⟨mul_pos ht'.1 hr',
        (mul_le_of_le_one_right ht'.1.le hr.2).trans_lt ht'.2⟩).le
    rw [hs]
    exact hj
  rw [abs_of_pos hpos] at hdet
  exact ⟨hdf,hdet⟩

#print axioms polar_bijective
#print axioms from_local_jacobian
end Helmholtz.Simple.Upper.Incoming.Boundary.PolarB8
end

