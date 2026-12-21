import HourBCuts
import HourEGreen

/-! Joint regularity of the chosen exterior point-source solutions.
There is no continuity requirement on the choice of the outgoing
resolvent. For fixed k, solve all columns using a single operator.
The free part is treated separately at its pole. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.HourD (ClassicalFacts Geometry)
open Helmholtz.Data (Medium)
open Helmholtz.Simple.Upper
open Helmholtz.Paper.WKB (freesource freeRay hankelScale TwoOrders)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_continuous nearObservation)
open Helmholtz.Direct.Comparison (InUnit freeField freeKernel)
open Helmholtz.Concentration.LocalResolvent (errorSource)
set_option maxHeartbeats 2100000

variable {H : Profile} {k C M : ℝ} {n : Medium} {R : WholeMap}
    {S : Set Medium} {s : Survey} {o : Observation}
local notation "Pt" => Helmholtz.Data.Plane

theorem joint_kernel_row (c : ClassicalFacts H) (hk : 0 < k) (x : Pt) :
    ∃ w : Bulk, ‖w‖ ≤ Real.sqrt (strength k^2*diskMass) ∧
      ∀ v : Bulk, (∫ y, green H k ‖x-y‖*v y ∂unitDisk) = inner ℂ w v := by
  let f := fun y ↦ conj (green H k ‖x-y‖)
  have hg := green_measurable c.relations k
  have hm : Measurable f := by unfold f; fun_prop
  have h (y : Pt) : ‖f y‖^2 ≤ strength k^2*‖x-y‖⁻¹ := by
    unfold f; rw [Complex.norm_conj]
    exact green_bound c.nicholson hk (norm_nonneg _)
  obtain ⟨hi,ht⟩ := unit_inverse x
  have hj : Integrable (fun y ↦ ‖f y‖^2) unitDisk := by
    refine (hi.const_mul (strength k^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h y
  have hmem := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hj
  refine ⟨hmem.toLp f,?_,?_⟩
  · rw [Real.le_sqrt (norm_nonneg _) (mul_nonneg (sq_nonneg _) mass_positive),
      Columns.energy_repr hmem]
    refine (integral_mono hj (hi.const_mul _) h).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  intro v
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hmem.coeFn_toLp] with y hy
  rw [hy,RCLike.inner_apply]
  simp [f,mul_comm]

theorem joint_pairing {V : ℝ → Bulk} {u : Pt → ℝ → ℂ}
    (hV : Continuous V) (hu : ∀ t, Continuous (fun x ↦ u x t))
    (hw : ∀ x, ∃ w : Bulk, ‖w‖ ≤ C ∧ ∀ t, u x t = inner ℂ w (V t)) :
    Continuous (Function.uncurry u) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let f := fun q : Pt × ℝ ↦ C*‖V q.2-V z.2‖ + ‖u q.1 z.2-u z.1 z.2‖
  have hf : Continuous f :=
    (continuous_const.mul (((hV.comp continuous_snd).sub continuous_const).norm)).add
      (((hu z.2).comp continuous_fst).sub continuous_const).norm
  have h₀ : f z = 0 := by simp [f]
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := hf.tendsto z
  rw [h₀] at ht
  refine squeeze_zero (fun q ↦ norm_nonneg _) ?_ ht
  intro q
  obtain ⟨w,h₁,h₂⟩ := hw q.1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u q.1 z.2) _).trans (add_le_add ?_ le_rfl)
  change ‖u q.1 q.2-u q.1 z.2‖ ≤ C*‖V q.2-V z.2‖
  rw [h₂,h₂,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))

def scatteredColumn (s : Survey) (o : Observation) (H : Profile) (n : Medium)
    (k : ℝ) (x : Pt) (t : ℝ) :=
  pointField s o n k t x - freesource H (boundaryPoint s.b t) k x

theorem joint_scattered (c : ClassicalFacts H) (h : TwoOrders H)
    (hm : 0 ≤ M) (hn : MaterialBound M n.n) (hd : ContDiff ℝ 1 n.n)
    (hk : 0 < k) (hr : CutAt H n k C R) (s : Survey) (o : Observation) :
    Continuous (Function.uncurry (scatteredColumn s (canonicalObservationE c h o) H n k)) := by
  let o' := canonicalObservationE c h o
  have hb := s.hd.trans s.hb
  have hb' := zero_lt_one.trans hb
  have hi := inv_lt_one_of_one_lt₀ hb
  let p := source c.relations c.nicholson hi hk hb' (full_geometry hb)
  have hp := source_value c.relations c.nicholson hi hk hb' (full_geometry hb)
  have hpc : Continuous p :=
    (expanded_source c.relations c.nicholson (by positivity) hi hk hb' (full_geometry hb)
      (c.graf k s.b hk hb')).1
  let W := Wcol k (correction k (compress R) (multiply hm hn)) p
  let V := fun t ↦ multiply hm hn (W (t/s.b))
  have hV : Continuous V := (multiply hm hn).continuous.comp
    ((Wcol_cont _ _ hpc).comp (continuous_id.div_const s.b))
  have hs := canonicalSourcesE c h s o (S:={n}) (by simpa using hd) hk
  have he (t : ℝ) : ∀ᵐ x ∂unitDisk, pointField s o' n k t x = W (t/s.b) x := by
    filter_upwards [physical_column hm hn hk hr.cut hs (show n ∈ ({n}:Set Medium) by simp) hp t,
      ae_restrict_mem ball_meas] with x hx hy
    rw [bulk,if_pos (show x ∈ ball (0:Pt) 1 from hy)] at hx
    exact hx
  apply joint_pairing (C:=Real.sqrt (strength k^2*diskMass)) hV
    (fun t ↦ canonicalContinuousE c h s o hd hk t)
  intro x
  obtain ⟨w,hw,hv⟩ := joint_kernel_row c hk x
  refine ⟨w,hw,?_⟩
  intro t
  let U := pointField s o' n k t
  let B := freesource H (boundaryPoint s.b t) k
  obtain ⟨h₁,h₂,h₃⟩ := canonicalFieldE c h s o hd hk t
  have hp' : ∀ᵐ z ∂unitDisk, U z = 1*W (t/s.b) z := by simpa [U] using he t
  have h₄ := sourceE_free c hm hn hk h₁ h₂ (freePointE c s hk t)
    (freeRadiatesE h hk _) h₃ hp'
  let f := fun z ↦ freeKernel H k x z*((k:ℂ)^2*errorSource 1 n.n U z)
  have h₅ : InUnit f := by
    intro z hz
    simp [f,errorSource,n.exterior z hz]
  change (U-B) x = inner ℂ w (V t)
  rw [h₄,← hv]
  change (∫ z, f z) = _
  rw [h₅.integral]
  obtain ⟨hden,_,hact,_⟩ := density_spec hm hn
  have hnz : ∀ᵐ z ∂unitDisk, z ≠ x := ae_restrict_of_ae (by apply ae_iff.mpr; simp)
  refine integral_congr_ae ?_
  filter_upwards [he t,hden,hact (W (t/s.b)),hnz] with z hz hu ha hx
  have hz' : ‖x-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.symm)
  simp only [f,U,V,green,if_neg hz',abs_of_nonneg (mul_nonneg hk.le (norm_nonneg _)),
    freeKernel,norm_sub_rev z x,errorSource,Pi.one_apply,Complex.ofReal_one,hz,ha,hu,material,
    Complex.ofReal_sub]
  push_cast
  ring

#print axioms joint_scattered
end Helmholtz.Optimality.AngularParity.Disk.Wide
end

noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Radial (Profile zero_measurable)
open Helmholtz.Data (Plane Medium)
open Helmholtz.HourD (ClassicalFacts Geometry)
open Helmholtz.Paper.WKB (freesource freeRay hankelScale TwoOrders)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_continuous nearObservation)
open Helmholtz.Optimality.AngularParity.Disk.Wide (scatteredColumn joint_scattered all_cuts)

set_option maxHeartbeats 800000 in
theorem joint_green {H : Profile} {S : Set Medium} {n : Medium} {k : ℝ}
    (c : ClassicalFacts H) (h : TwoOrders H) (g : Geometry S) (hn : n ∈ S)
    (hk : 1 ≤ k) (s : Survey) (o : Observation) :
    let o' := canonicalObservationE c h o
    Measurable (Function.uncurry (bulk s o' n k)) ∧
      Measurable (Function.uncurry (nearObservation o'.green n s.b k)) := by
  let o' := canonicalObservationE c h o
  obtain ⟨M,C,hM,_,hcuts⟩ := all_cuts c g
  obtain ⟨hm,hd,hr⟩ := hcuts n hn
  obtain ⟨R,hR⟩ := hr k hk
  have hk' := zero_lt_one.trans_le hk
  have hc := joint_scattered c h hM hm hd hk' hR s o
  let J := fun z : Plane × ℝ ↦ pointField s o' n k z.2 z.1
  let d := fun z : Plane × ℝ ↦ k*‖z.1-boundaryPoint s.b z.2‖
  have hm' : Measurable d :=
    (measurable_const (a := k)).mul ((measurable_fst.sub
      ((boundary_continuous s.b).measurable.comp measurable_snd)).norm)
  have hfree : Measurable (fun z : Plane × ℝ ↦ freesource H (boundaryPoint s.b z.2) k z.1) := by
    have he : (fun z : Plane × ℝ ↦ freesource H (boundaryPoint s.b z.2) k z.1) =
        fun z ↦ hankelScale k * H 0 |d z| := by
      funext z
      rw [abs_of_nonneg (show 0 ≤ d z by unfold d; positivity)] <;> rfl
    rw [he]
    exact (measurable_const (a := hankelScale k)).mul ((zero_measurable c.relations).comp hm')
  have hj : Measurable J := by
    have he : J = fun z : Plane × ℝ ↦ scatteredColumn s o' H n k z.1 z.2 +
        freesource H (boundaryPoint s.b z.2) k z.1 := by
      funext z
      exact (sub_add_cancel _ _).symm
    rw [he]
    exact hc.measurable.add hfree
  constructor
  · classical
    change Measurable (fun z : Plane × ℝ => if z.1 ∈ Metric.ball (0:Plane) 1 then J z else (0:ℂ))
    apply Measurable.ite _ hj measurable_const
    exact (show MeasurableSet (Metric.ball (0:Plane) 1) from measurableSet_ball).preimage measurable_fst
  let b := fun z : ℝ × ℝ => (boundaryPoint s.b z.1,z.2)
  have hb : Measurable b := ((boundary_continuous s.b).measurable.comp measurable_fst).prodMk measurable_snd
  change Measurable (J ∘ b)
  exact hj.comp hb

#print axioms joint_green
end Helmholtz.Simple.Upper
end
