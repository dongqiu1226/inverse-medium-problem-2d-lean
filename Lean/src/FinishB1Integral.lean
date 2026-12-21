import FinishB1Field
import NextB1FirstHit

/-! On the unit time interval the Volterra equation has at most one
continuous solution. This also identifies an implicit-function chart
with the actual geodesic for every nearby physical parameter. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric MeasureTheory
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Interfaces.RayForms.OpticalPath (Path liftPhase)
open Helmholtz.Convexity (solution)
open Helmholtz.WFB2.Paths (integrate integrate_apply clamp_continuous clamp_mem
  integrate_derivative)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

theorem integral_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : C(I,E)) {M : ℝ} (hM : 0 ≤ M) (he : f = integrate g)
    (h : ∀ t, ‖g t‖ ≤ M * ‖f t‖) (k : ℕ) (t : I) :
    ‖f t‖ ≤ M^k / k.factorial * ‖f‖ * (t:ℝ)^k := by
  induction k generalizing t with
  | zero => simpa using f.norm_coe_le_norm t
  | succ k ih =>
    let C := M^k / k.factorial * ‖f‖
    have hu (s : ℝ) (hs : s ∈ Icc (0:ℝ) (t:ℝ)) :
        ‖g (Helmholtz.WFB2.Paths.clamp s)‖ ≤ M*C*s^k := by
      rw [mul_assoc]
      apply (h _).trans
      apply mul_le_mul_of_nonneg_left _ hM
      rw [clamp_mem (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1,hs.2.trans t.property.2⟩)]
      exact ih _
    rw [show f t = _ from congrArg (fun w : C(I,E) => w t) he,integrate_apply]
    refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
    have h₁ : Continuous (fun s => ‖g (Helmholtz.WFB2.Paths.clamp s)‖) :=
      (g.continuous.comp clamp_continuous).norm
    have h₂ : Continuous (fun s : ℝ => M * C * s^k) := by fun_prop
    refine (intervalIntegral.integral_mono_on t.property.1 (h₁.intervalIntegrable _ _)
      (h₂.intervalIntegrable _ _) hu).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),
      sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ M]
    unfold C
    field_simp
    <;> ring

theorem integral_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : C(I,E)} {M : ℝ} (hM : 0 ≤ M) (he : f = integrate g)
    (h : ∀ t, ‖g t‖ ≤ M * ‖f t‖) : f = 0 := by
  obtain ⟨k,hk⟩ := (Real.summable_pow_div_factorial M).tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  by_contra hne
  have hv := norm_pos_iff.mpr hne
  refine (not_lt_of_ge ?_) (mul_lt_of_lt_one_left hv hk)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (integral_estimate f g hM he h k t).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ t.property.1 t.property.2))

def fieldPath (n : Medium) (hn : ContDiff ℝ 2 n.n) : C(PhaseState,PhaseState) :=
  ⟨geodesicField n,(field_c1 hn).continuous⟩

variable {n : Medium} {R : ℝ}

theorem solution_all (hd : SimpleDisc n R) (x v : Plane) :
    solution n x v (traceRay n x v) := by
  obtain ⟨Z,hZ⟩ := global_optical_solution (smaller hd le_rfl hd.1) x v
  rw [traceRay_unique hd.2.1 hZ]
  exact hZ

def track (hd : SimpleDisc n R) (p : PhaseState) : Path where
  toFun t := traceRay n p.1 p.2 (t:ℝ)
  continuous_toFun := (continuous_iff_continuousAt.mpr
    (fun t => ((solution_all hd p.1 p.2).2 t).continuousAt)).comp continuous_subtype_val

theorem track_eq (hd : SimpleDisc n R) (p : PhaseState) :
    track hd p - integrate ((fieldPath n hd.2.1).comp (track hd p)) = liftPhase p := by
  let z := traceRay n p.1 p.2
  have hz := solution_all hd p.1 p.2
  let f := (fieldPath n hd.2.1).comp (track hd p)
  have ha (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt z (f (Helmholtz.WFB2.Paths.clamp s)) s := by
    rw [clamp_mem hs]
    exact hz.2 s
  ext1 t
  change z t - integrate f t = p
  rw [integrate_derivative z f ha t,sub_sub_cancel]
  exact hz.1

theorem track_unique (hd : SimpleDisc n R) {p : PhaseState} {w : Path}
    (h : w - integrate ((fieldPath n hd.2.1).comp w) = liftPhase p) :
    w = track hd p := by
  let z := track hd p
  let F := fieldPath n hd.2.1
  let B := max ‖w‖ ‖z‖
  obtain ⟨K,hK⟩ := (field_c1 hd.2.1).contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:PhaseState) B) (isCompact_closedBall _ _)
  have he : w-z = integrate (F.comp w - F.comp z) := by
    have h₀ : w - integrate (F.comp w) = z - integrate (F.comp z) :=
      h.trans (track_eq hd p).symm
    rw [map_sub]
    calc
      w-z = (w-integrate (F.comp w)) - (z-integrate (F.comp z)) +
        (integrate (F.comp w) - integrate (F.comp z)) := by abel
      _ = _ := by rw [h₀, sub_self, zero_add]
  apply sub_eq_zero.mp
  apply integral_unique K.coe_nonneg he
  intro t
  have hw := mem_closedBall_zero_iff.mpr ((w.norm_coe_le_norm t).trans (le_max_left ‖w‖ ‖z‖))
  have hz := mem_closedBall_zero_iff.mpr ((z.norm_coe_le_norm t).trans (le_max_right ‖w‖ ‖z‖))
  simpa only [dist_eq_norm] using! hK.dist_le_mul _ hw _ hz

#print axioms track_unique
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
