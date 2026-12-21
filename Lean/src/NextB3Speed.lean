import NextB3Cursor

/-! Nondegeneracy of the angular speed. The change of emission
point has speed one. The radial part of the change of initial
velocity accounts for at most |d'|, so that the transverse part
is bounded away from zero by the incidence estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.Stationary Helmholtz.Paper.WKB
open Helmholtz.Paper.Stationary.Critical
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Interfaces.RayForms (exponential canonicalOrbit canonical_solution)
open Helmholtz.Interfaces.RayForms.OpticalPath
  (velocityDerivative exponential_deriv inverse_joint)
open Helmholtz.P1S5Prior (Param media compact_family covers)
open Helmholtz.Convexity (components)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Defect (pole pole_norm)
open Helmholtz.Simple.Rigidity (arcTangent arc_derivative)
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 512

variable {s : Survey} {R D H t M U : ℝ} {x : Plane}
  {S : Set Medium} {hs : SimpleFamily S} {a : Param S}

theorem exp_cap (hs : SimpleFamily S) (hne : S.Nonempty) (D V : ℝ) :
    ∃ M, 0 < M ∧ ∀ a : Param S, ∀ x v : Plane, ‖x‖ ≤ D → ‖v‖ ≤ V →
      ‖velocityDerivative hs a x v‖ ≤ M := by
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  have hc : Continuous (fun p : Param S × Plane × Plane =>
      velocityDerivative hs p.1 p.2.1 p.2.2) :=
    (continuous_const.clm_comp ((inverse_joint hs hne).clm_comp
      continuous_const)).clm_comp continuous_const
  have hk := (isCompact_univ (X:=Param S)).prod ((isCompact_closedBall (0:Plane) D).prod
    (isCompact_closedBall (0:Plane) V))
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨|B|+1,by positivity,fun a x v hx hv =>
    (hB (a,x,v) ⟨mem_univ _,mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr hv⟩).trans
      ((le_abs_self _).trans (by linarith))⟩

theorem longitudinal (hne : S.Nonempty)
    (h : Inside s (media hs a) R x) (t : ℝ) :
    let v := velocity (media hs a) x (pole s t)
    ‖velocityDerivative hs a x v (compass s (media hs a) x t)‖ =
      scaleIndex (media hs a) x := by
  let n := media hs a
  let y := pole s t
  let v := velocity n x y
  let E := exponential (canonicalOrbit hs) a x
  have hv := h.valid t
  have hl : link n x y = canonicalOrbit hs a x v :=
    hv.eq (canonical_solution hs a x v) (Flow.evaluated hs a hv)
  have he : (fun z : ℝ => E (z • v)) = path n x y := by
    funext z
    rw [path,hl]
    exact Flow.scaled hs a x v z
  have hd : HasDerivAt (fun z : ℝ => E (z • v)) (velocityDerivative hs a x v v) 1 :=
    (exponential_deriv hs hne a x v).comp_hasDerivAt_of_eq 1
      (by simpa using (hasDerivAt_id' (1:ℝ)).smul_const v) (one_smul ℝ v).symm
  rw [he] at hd
  have hh := hd.unique (components hv.sol 1).1
  have hp : ‖(link n x y 1).2‖ = timeAt s n x t := by
    have hz := hv.speed 1
    rw [hv.stop,n.exterior _ (by rw [pole_norm]; exact (s.hd.trans s.hb).le),
      Real.sqrt_one,one_mul,← h.measured] at hz
    exact hz
  change ‖velocityDerivative hs a x v (compass s n x t)‖ = scaleIndex n x
  rw [h.compass_eq,map_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_pos (index_pos _ _),abs_of_pos (h.time_pos t)]
  change scaleIndex n x / timeAt s n x t * ‖velocityDerivative hs a x v v‖ = _
  rw [hh,hp,div_mul_cancel₀ _ (h.time_pos t).ne']

theorem transverse_speed (hne : S.Nonempty)
    (h : Inside s (media hs a) R x) (t : ℝ)
    (hd : Differentiable ℝ (timeAt s (media hs a) x))
    (hv : Differentiable ℝ (compass s (media hs a) x)) :
    let n := media hs a
    let v := velocity n x (pole s t)
    1 ≤ |deriv (timeAt s n x) t| +
       ‖velocityDerivative hs a x v‖ * (‖v‖ * |speedOf (compass s n x) t|) := by
  let n := media hs a
  let E := exponential (canonicalOrbit hs) a x
  let f := timeAt s n x
  let V := compass s n x
  let v := velocity n x (pole s t)
  let L := velocityDerivative hs a x v
  let k := scaleIndex n x
  have hk : 0 < k := index_pos _ _
  have he : (fun z => E ((-f z/k) • V z)) = pole s := by
    funext z
    change E ((-timeAt s n x z / scaleIndex n x) • compass s n x z) = _
    rw [h.recover]
    exact Flow.evaluated hs a (h.valid z)
  have h₁ : HasDerivAt (fun z => (-f z/k) • V z)
      ((-deriv f t/k) • V t + (-f t/k) • (speedOf V t • quarter (V t))) t := by
    simpa only [add_comm] using!
      (((hd t).hasDerivAt.neg.div_const k).smul (spin_derivative hv h.unit t))
  have h₂ := (exponential_deriv hs hne a x v).comp_hasDerivAt_of_eq t h₁ (h.recover t).symm
  change HasDerivAt (fun z => E ((-f z/k) • V z)) (L _) t at h₂
  rw [he] at h₂
  have h₃ := h₂.unique (arc_derivative (zero_lt_one.trans (s.hd.trans s.hb)) t)
  rw [map_add] at h₃
  have h₄ : ‖L ((-deriv f t/k) • V t)‖ = |deriv f t| := by
    have hu : ‖L (V t)‖ = k := longitudinal hne h t
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hk,
      hu,div_mul_cancel₀ _ hk.ne']
  have h₅ : ‖(-f t/k) • (speedOf V t • quarter (V t))‖ = ‖v‖ * |speedOf V t| := by
    have heq : v = (-f t/k) • V t := (h.recover t).symm
    rw [heq,norm_smul,norm_smul,norm_smul,quarter_norm,
      show ‖V t‖ = 1 from h.unit t,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    1 = ‖arcTangent s.b t‖ := (tangent_unit _ _).symm
    _ ≤ _ := by
      rw [← h₃]
      refine (norm_add_le _ _).trans (add_le_add h₄.le ?_)
      exact (L.le_opNorm _).trans_eq (congrArg (‖L‖ * ·) h₅)

theorem incidence_gap {n : Medium} {Z : Directions}
    (h : Geodesics s n Z D) (hx : x ∈ InDisk s.D) (t : ℝ) :
    |deriv (timeAt s n x) t| + s.c^2/2 ≤ 1 := by
  have hx' := ball_subset_ball h.larger.le hx
  have he := cos_sq h.heading (s.hd.trans h.larger) h.smaller hx' t
  have hc := h.bound.trans
    (h.heading.cosine (s.hd.trans h.larger) h.smaller hx' t).2.1
  unfold timeAt
  nlinarith [pow_le_pow_left₀ s.hc.le hc 2,
    sq_nonneg (1-|deriv ((s.model n).travel x) t|),sq_abs (deriv ((s.model n).travel x) t)]

#print axioms exp_cap
#print axioms longitudinal
#print axioms transverse_speed
end Helmholtz.Simple.Upper.Adaptive
end
