import NativeTools
import WFC2FinishLift
import HourFundamental
import WFC2NextGradient

/- The disk carries comap area. Lift the weak equation and its source
   to a genuine L² Poisson graph, then restrict its two weak partials. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open InnerProductSpace Laplacian
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
open Helmholtz.HourD Helmholtz.Direct.Comparison
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.LocalResolvent (lap)
open Helmholtz.Nontrapping (chart)
open Helmholtz.Direct.Cut (Space)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (mem_ball)
namespace Helmholtz.Instability.P1HS.Cone.Source.LocalGraph
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace
open WFC1.RigidStrip (diff)
set_option maxHeartbeats 1200000
local notation "X" => Waves area
local notation "Pt" => Helmholtz.Data.Plane
variable {D : Set ℂ} {u g : X} {h r : ℝ} {M : Model ℂ}

def lift (u : X) : Space := (extend_plane_mem u).toLp _

theorem lift_pair (f : C(Disk,ℂ)) (u : X) (p : Pt → ℂ)
    (he : ∀ y : Disk, p (chart.symm (coordinates y)) = conj (f y)) :
    inner ℂ (embed area f) u = ∫ x, lift u x * p x := by
  have hh : (∫ x, lift u x * p x) = ∫ x, extendPlane u x * p x := by
    apply integral_congr_ae
    filter_upwards [(extend_plane_mem u).coeFn_toLp] with x hx
    exact congrArg (fun z => z * p x) hx
  rw [hh,L2.inner_def,disk_integral_plane _ (fun x hx => by rw [extend_plane_zero u hx,zero_mul])]
  apply integral_congr_ae
  filter_upwards [embed_ae area f] with y hy
  rw [hy,extend_plane_val,he,RCLike.inner_apply]

theorem pull_mem (w : Space) :
    MemLp (fun x => w (chart.symm (coordinates x))) 2 area := by
  have h : MemLp ((w : Pt → ℂ) ∘ chart.symm) 2 (Measure.map coordinates area) := by
    rw [coord_area]
    exact ((Lp.memLp w).comp_measurePreserving chart.symm.measurePreserving).restrict _
  rw [coord_embed.measurableEmbedding.memLp_map_measure_iff] at h
  exact h

def pull (w : Space) : X := (pull_mem w).toLp _

theorem pull_pair (f : C(Disk,ℂ)) (w : Space) (p : Pt → ℂ)
    (hs : ∀ x, 4 < ‖x‖ → p x = 0)
    (he : ∀ y : Disk, p (chart.symm (coordinates y)) = conj (f y)) :
    inner ℂ (embed area f) (pull w) = ∫ x, w x * p x := by
  rw [L2.inner_def,disk_integral_plane _ (fun x hx => by rw [hs x hx,mul_zero])]
  apply integral_congr_ae
  filter_upwards [embed_ae area f,(pull_mem w).coeFn_toLp] with y hy hw
  rw [hy,he,RCLike.inner_apply]
  exact congrArg (fun z => z * conj (f y)) hw

def diskTest {φ : Pt → ℂ} (hp : Here 4 φ) : CompactTest :=
  ⟨⟨φ ∘ chart.symm,hp.1.continuous.comp chart.symm.continuous⟩,
    hp.1.comp chart.symm.toContinuousLinearMap.contDiff,
    fun z hz => hp.test.2 _ (by rw [chart.symm.norm_map]; exact hz.le)⟩

theorem free_identity {φ : Pt → ℂ} (hp : Here 4 φ) (h : ℝ) (z : ℂ) :
    kinetic h (diskTest hp).val z + (diskTest hp).val z =
      (h:ℂ)^2 * (-lap φ (chart.symm z)) := by
  have he : (diskTest hp).val ∘ chart = φ := by
    funext x
    change φ (chart.symm (chart x)) = φ x
    rw [chart.symm_apply_apply]
  have hs := rhs_chart (diskTest hp).property.1 (chart.symm z)
  rw [he,chart.apply_symm_apply,rhs,kinetic,Complex.real_smul] at hs
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply,one_pow,Complex.ofReal_neg,
    Complex.ofReal_one,neg_one_mul] at hs
  rw [kinetic,Complex.real_smul,lap_dx hp.1]
  rw [Complex.ofReal_neg,Complex.ofReal_pow]
  change - (h:ℂ)^2 * Δ ((diskTest hp).val : ℂ → ℂ) z - φ (chart.symm z) +
    φ (chart.symm z) = _
  change -(dx 0 (dx 0 φ) (chart.symm z) + dx 1 (dx 1 φ) (chart.symm z)) -
    φ (chart.symm z) = -Δ ((diskTest hp).val : ℂ → ℂ) z - φ (chart.symm z) at hs
  linear_combination -(h:ℂ)^2 * hs

theorem lifted_graph (hh : 0 < h)
    (hw : Weak insertTest (freeDifferential h) (baseOp area coordinates M) u g) :
    InGraph 4 (lift u) ((((h:ℂ)^2)⁻¹ • lift (u + baseOp area coordinates M u + g)) : Space) := by
  apply (graph_iff (r:=4) (u:=lift u) (v:=((h:ℂ)^2)⁻¹ • lift (u + baseOp area coordinates M u + g))).mpr
  intro φ hp
  let v := conjugated (diskTest hp)
  let w := u + baseOp area coordinates M u + g
  have ht : inner ℂ (insertTest v) w = hp.test.action (lift w) := by
    rw [hp.test.eval]
    exact lift_pair (v.val.comp coordinates) w φ (fun y => by
      change φ (chart.symm (coordinates y)) = conj (conj (φ (chart.symm (coordinates y))))
      rw [starRingEnd_self_apply])
  have hd : inner ℂ (freeDifferential h v + insertTest v) u =
      (h:ℂ)^2 * hp.negative.action (lift u) := by
    rw [freeDifferential,insertTest,← map_add,hp.negative.eval,← integral_const_mul]
    have ha : (fun x => (h:ℂ)^2 * (lift u x * (-lap φ) x)) =
        fun x => lift u x * ((h:ℂ)^2 * (-lap φ x)) := by
      funext x
      rw [Pi.neg_apply,mul_left_comm]
    rw [ha]
    apply lift_pair
    intro y
    change _ = conj (kinetic h (conjugated (diskTest hp)).val (coordinates y) +
      conj ((diskTest hp).val (coordinates y)))
    rw [kinetic_conj,← map_add,starRingEnd_self_apply,free_identity]
  have he := hw v
  rw [differential,inner_sub_left,← adjoint_inner_right,self_base] at he
  change hp.negative.action (lift u) = hp.test.action (((h:ℂ)^2)⁻¹ • lift w)
  rw [map_smul,smul_eq_mul,← ht]
  have hne : (h:ℂ)^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne')
  apply mul_left_cancel₀ hne
  rw [← mul_assoc ((h:ℂ)^2) (((h:ℂ)^2)⁻¹),mul_inv_cancel₀ hne,one_mul,← hd,inner_add_left]
  unfold w
  rw [inner_add_right,inner_add_right]
  linear_combination he


theorem derivative_back (hr : r < 4) (hd : ∀ z ∈ D, ‖z‖ < r)
    (i : Fin 2) {V : Space} (hv : WeakPartial r i (lift u) V) :
    DerivativeOn D u (pull V) (chart (basisVec i)) := by
  intro v hsub
  let p : Pt → ℂ := v.val ∘ chart
  let f : Pt → ℂ := Complex.conjCLE ∘ p
  have hp : ContDiff ℝ ∞ p := v.property.1.comp chart.toContinuousLinearMap.contDiff
  have hs : ContDiff ℝ ∞ f := Complex.conjCLE.contDiff.comp hp
  have hf : tsupport f ⊆ chart ⁻¹' tsupport v.val := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage chart.continuous)
    intro x hx
    apply subset_tsupport
    intro h
    exact hx (by change conj (v.val (chart x)) = 0; rw [h,map_zero])
  have hball {x : Pt} (hx : x ∈ tsupport f) : ‖x‖ < r := by
    rw [← chart.norm_map x]
    exact hd _ (hsub (hf hx))
  have ht : Here r f := by
    refine ⟨hs,?_,fun _ hx => mem_ball.mpr (hball hx)⟩
    exact (isCompact_closedBall (0:Pt) r).of_isClosed_subset (isClosed_tsupport _)
      (fun _ hx => mem_closedBall_zero_iff.mpr (hball hx).le)
  have hj : dx i f = fun x => conj (dx i p x) := by
    funext x
    have he := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      (hp.differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ p) x (basisVec i) = _
    rw [he.fderiv]
    rfl
  have h₁ : inner ℂ (insertTest v) (pull V) = ∫ x, V x * f x := by
    apply pull_pair _ _ _ (fun x hx => ht.test.2 _ (by linarith))
    intro y
    change conj (v.val (chart (chart.symm (coordinates y)))) = conj (v.val (coordinates y))
    rw [chart.apply_symm_apply]
  have h₂ : inner ℂ (testDiff v (chart (basisVec i))) u = ∫ x, lift u x * dx i f x := by
    apply lift_pair
    intro y
    rw [hj]
    unfold p
    rw [dx_chart i v.property.1]
    change conj (diff (chart (basisVec i)) v.val (chart (chart.symm (coordinates y)))) = _
    rw [chart.apply_symm_apply]
    rfl
  have hz := (hv f ht).2
  rw [integral_add ((ht.gradient i).integrable (lift u)) (ht.test.integrable V)] at hz
  rw [h₁,h₂]
  exact eq_neg_of_add_eq_zero_right hz

theorem regular {H : Helmholtz.Radial.Profile} (c : ClassicalFacts H) : InteriorRegularity := by
  intro M h hh u g hw D _ hd
  have hc : IsClosed (chart ⁻¹' closure D) := isClosed_closure.preimage chart.continuous
  obtain ⟨s,hs,hs',hsub⟩ := Multiplier.compact_radius (by norm_num : (0:ℝ) < 4) hc (by
    intro x hx
    have hb := hd (show chart x ∈ closure D from hx)
    rw [Metric.mem_ball, dist_zero_right,chart.norm_map] at hb
    exact mem_ball.mpr hb)
  let r := (s+4)/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 4 := by unfold r;linarith
  have hd' : ∀ z ∈ D, ‖z‖ < r := by
    intro z hz
    have he : chart.symm z ∈ chart ⁻¹' closure D := by
      rw [mem_preimage,chart.apply_symm_apply]
      exact subset_closure hz
    have hl := mem_closedBall_zero_iff.mp (hsub he)
    rw [chart.symm.norm_map] at hl
    unfold r
    linarith
  obtain ⟨_,_,hP⟩ := c.poisson r 4 hr hr'
  obtain ⟨_,A,_,hA,_⟩ := hP (lift u) (((h:ℂ)^2)⁻¹ • lift (u + baseOp area coordinates M u + g))
    (lifted_graph hh hw)
  have h₀ : chart (basisVec 0) = 1 := by
    apply chart.symm.injective
    rw [chart.symm_apply_apply]
    ext i
    fin_cases i
    · change (1:ℝ) = (1:ℂ).re
      simp
    · change (0:ℝ) = (1:ℂ).im
      simp
  have h₁ : chart (basisVec 1) = Complex.I := by
    apply chart.symm.injective
    rw [chart.symm_apply_apply]
    ext i
    fin_cases i
    · change (0:ℝ) = Complex.I.re
      simp
    · change (1:ℝ) = Complex.I.im
      simp
  refine ⟨pull (A 0),pull (A 1),?_,?_⟩
  · rw [← h₀]
    exact derivative_back (u:=u) hr' hd' 0 (V:=A 0) (hA 0)
  · rw [← h₁]
    exact derivative_back (u:=u) hr' hd' 1 (V:=A 1) (hA 1)

#print axioms lifted_graph
#print axioms derivative_back
#print axioms regular
end Helmholtz.Instability.P1HS.Cone.Source.LocalGraph
end
