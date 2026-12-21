import HourBTransfer
import CoWKBVolume

/-! main.tex 1492–1493, 1538–1540, 1961–1965. Restrict the actual
Green function to the unit disk and restore the unsmoothed correction.
The larger disk in the stationary kernel has already been removed using
the support of the physical contrast. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar Helmholtz.Data
open Helmholtz.Paper.SmoothRows Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift.Single
open MeasureTheory Filter Set Metric
open scoped Real
set_option maxHeartbeats 1600000

def rowCost (s : Survey) (M : ℝ) := Real.sqrt ((perimeter s).real univ) * M

theorem row_of_sup {s : Survey} {M : ℝ} {P : Probe} (hp : BoundedProbe P M) :
    Columns.rowBudget (perimeter s) P (rowCost s M) := by
  letI : IsFiniteMeasure (perimeter s) := observation_edge_finite _
  intro x
  have hm : Measurable (P x) := hp.slice measurable_const measurable_id
  have hi : MemLp (P x) 2 (perimeter s) := Columns.bounded_L2 hm (hp.2 x)
  have hi' := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hi
  refine (integral_mono hi' (integrable_const (M^2))
    (fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (hp.2 x t) 2)).trans_eq ?_
  rw [integral_const,smul_eq_mul,rowCost,mul_pow,Real.sq_sqrt measureReal_nonneg]

structure VolumeSettings (s : Survey) where
  l : ℝ
  P : ℝ
  A : ℝ
  D : ℝ
  hp : 0 ≤ P
  ha : 0 ≤ A
  hd : 0 ≤ D
  disk : diskInequalities l s.b P

def VolumeSettings.cap {s : Survey} (v : VolumeSettings s) :=
  s.A+(v.D+s.A)+v.P*v.A

def VolumeSettings.error {s : Survey} (v : VolumeSettings s) :=
  volumeCost s.b v.A v.D

theorem VolumeSettings.error_nonneg {s : Survey} (v : VolumeSettings s) : 0 ≤ v.error := by
  unfold error volumeCost uniformCost
  positivity

def VolumeSettings.At {s : Survey} (v : VolumeSettings s) (o : Observation)
    (a : Medium) (k : ℝ) : Prop :=
  Measurable (Function.uncurry (bulk s o a k)) ∧
  ∃ (c : InteriorPhase) (u : ℝ → Plane → ℂ),
    (∀ t, Continuous (u t) ∧ scaledH2 v.l (1/k) (u t) (v.A/(k*Real.sqrt k))) ∧
    (∀ x ∈ ball (0:Plane) 1, ∀ t, |c x t-(s.model a).correction x t| ≤
      v.D*(Real.sqrt k)⁻¹) ∧
    (∀ x ∈ ball (0:Plane) 1, ∀ t, bulk s o a k x t =
      wkb k ((s.model a).travel x t) ((s.model a).base x t) (c x t) - u t x)

theorem volume_data {s : Survey} {v : VolumeSettings s} {o : Observation} {a : Medium}
    {k : ℝ} (hk : 1 ≤ k) (hg : (s.model a).Regular s.D s.A) (h : v.At o a k) :
    BoundedProbe (bulk s o a k) v.cap ∧
      Columns.hs (interior 1) (perimeter s) (bulk s o a k-corrected s a k) ≤
        v.error*k⁻¹*Real.sqrt (k⁻¹) := by
  letI : IsFiniteMeasure (perimeter s) := observation_edge_finite _
  letI := observation_disk_finite 1
  obtain ⟨hm,c,u,hu,hc,he⟩ := h
  have hA := zero_lt_one.trans_le hg.1
  have hD := v.hd
  have hP := v.hp
  have hv := v.ha
  have hk' := zero_lt_one.trans_le hk
  have hc' (x : Plane) (hx : x ∈ ball (0:Plane) 1) (t : ℝ) :
      |(s.model a).base x t| ≤ s.A ∧ |c x t| ≤ v.D+s.A := by
    obtain ⟨h₁,h₂,_⟩ := hg.2.2.2.2.2 x (ball_subset_ball s.hd.le hx)
    have hs : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk
    have h₃ := (hc x hx t).trans (mul_le_of_le_one_right hD (inv_le_one_of_one_le₀ hs))
    refine ⟨by simpa using h₁.value t,?_⟩
    have h₄ : |(s.model a).correction x t| ≤ s.A := by simpa using h₂.value t
    simpa only [sub_add_cancel] using (abs_add_le (c x t-(s.model a).correction x t)
      ((s.model a).correction x t)).trans (add_le_add h₃ h₄)
  have hb := interior_amplitude hk v.ha v.hp v.disk hu hc' he
  have hw : BoundedProbe (bulk s o a k) v.cap := by
    refine ⟨hm,?_⟩
    intro x t
    by_cases hx : x ∈ ball (0:Plane) 1
    · exact hb x hx t
    rw [bulk,if_neg hx,norm_zero]
    unfold VolumeSettings.cap
    positivity
  refine ⟨hw,?_⟩
  let F := s.model a
  let f := bulkR k F.travel F.base F.correction (bulk s o a k)
  let g := Function.uncurry (bulk s o a k-corrected s a k)
  have hfg : g =ᵐ[(interior 1).prod (perimeter s)] f := by
    have hn : ∀ᵐ x ∂interior 1, x ∈ ball (0:Plane) 1 :=
      ae_restrict_mem measurableSet_ball
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with q hq
    simp only [g,f,F,Function.uncurry,Pi.sub_apply,corrected,Optics.field,
      if_pos (ball_subset_ball s.hd.le hq),Optics.amplitude,Optics.next,bulkR,Bool.false_eq_true,
      if_false]
  have hg' : Measurable g := hm.sub (hg.field_meas k false)
  have hf : AEStronglyMeasurable f ((interior 1).prod (perimeter s)) :=
    hg'.aestronglyMeasurable.congr hfg
  have hr := volume_remainder hk v.ha v.hd v.disk (Eventually.of_forall hu) hf hc he
  have hi : Integrable (fun q ↦ ‖f q‖^2) ((interior 1).prod (perimeter s)) := hr.1
  have hgf : (fun q ↦ ‖f q‖^2) =ᵐ[(interior 1).prod (perimeter s)] fun q ↦ ‖g q‖^2 := by
    filter_upwards [hfg] with q hq
    rw [hq]
  have hj := hi.congr hgf
  have hcst : v.error/(k*Real.sqrt k) = v.error*k⁻¹*Real.sqrt (k⁻¹) := by
    rw [Real.sqrt_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← hcst]
  apply le_of_sq_le_sq _ (div_nonneg v.error_nonneg (by positivity))
  rw [Columns.hs_sq]
  exact (integral_prod_symm _ hj).symm.le.trans ((integral_congr_ae hgf).symm.le.trans hr.2)

#print axioms volume_data
end Helmholtz.Simple.Upper
end
