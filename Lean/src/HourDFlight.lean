import HourDClosed
import HourDPhaseCut
import CnOpticalFlow

/-!
Escape for the smoothed family. No uniform Lipschitz constant on
the Hamilton vector fields is used. The compactness argument works
on the entire closed energy band and passes through actual C¹
limits of the metrics. The exterior straight-line argument works
also at a tangential crossing.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Trajectory Hamilton)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
namespace Helmholtz.HourD.Flight

variable {m : Plane → ℝ} {C E R a b : ℝ} {z : ℝ → Plane × Plane}

theorem actual_of_trajectory {q : Plane × Plane} (h : Trajectory m q z) : actual m z := by
  intro t
  refine ⟨(h.2 t).fst,_,(h.2 t).snd,?_⟩
  intro w
  simp only [Hamilton,real_inner_smul_right,real_inner_comm (gradient m (z t).1) w,
    inner_gradient_left]

theorem exits (hn : Nontrapping m) (hm : Bounds m C) (hd : ContDiff ℝ 1 m)
    (hz : actual m z) (he : 0 < level m (z 0)) (R : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ R < ‖(z t).1‖ := by
  let c := (Real.sqrt (4*level m (z 0)))⁻¹
  have hc : 0 < c := by unfold c; positivity
  let y := dilatePath c (project m ∘ z)
  have hy : geodesic m y := (hz.to_geodesic hm hd).dilate c
  have hv (t : ℝ) : m (y t).1 * ‖(y t).2‖^2 = 1 := by
    have h₀ : level m (z (c*t)) = level m (z 0) :=
      energy_conserved (hd.differentiable one_ne_zero) hm.pos hz 0 _
    have h₁ := project_speed hm.pos (z (c*t))
    rw [h₀] at h₁
    change m (z (c*t)).1 * ‖c • (project m (z (c*t))).2‖^2 = 1
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_left_comm,mul_comm (c^2)]
    rw [h₁,show c^2 = (4*level m (z 0))⁻¹ by
      unfold c; rw [inv_pow,Real.sq_sqrt (by positivity)]]
    exact mul_inv_cancel₀ (by positivity)
  have hout := (hn y hy hv _ (isCompact_closedBall (0:Plane) R)).1
  obtain ⟨t,ht,he'⟩ := ((eventually_ge_atTop (0:ℝ)).and hout).exists
  refine ⟨c*t,by positivity,?_⟩
  exact lt_of_not_ge fun h => he' (mem_closedBall_zero_iff.mpr h)

theorem in_ball {X P : ℝ → Plane} (hm : Bounds m C) (hd : ContDiff ℝ 1 m)
    (hf : flatOutside m R) (h : solves m X P) (he : 0 < energy m X P 0)
    (ha : ‖X a‖ ≤ R) (hb : ‖X b‖ ≤ R) :
    ∀ u ∈ Icc a b, ‖X u‖ ≤ R := by
  intro u hu
  by_contra! hbad
  have hx : Continuous X := continuous_iff_continuousAt.mpr fun s => (h s).1.continuousAt
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu⟩ hx.norm.continuousOn
  have hhi : R < ‖X t‖ := hbad.trans_le (hmax hu)
  have hl : a < t := ht.1.lt_of_ne (by intro e; rw [← e] at hhi; linarith)
  have hr : t < b := ht.2.lt_of_ne (by intro e; rw [e] at hhi; linarith)
  have ho : IsOpen {s : ℝ | R < ‖X s‖} := isOpen_lt continuous_const hx.norm
  obtain ⟨r,hr',hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Icc_mem_nhds hl hr) (ho.mem_nhds hhi))
  have hlocal (s : ℝ) (hs : s ∈ ball t r) := (hsub hs).2
  have hp : t+r/2 ∈ ball t r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hn : t-r/2 ∈ ball t r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hu' : ‖X (t+r/2)‖ ≤ ‖X t‖ := hmax (hsub hp).1
  have hv' : ‖X (t-r/2)‖ ≤ ‖X t‖ := hmax (hsub hn).1
  rw [exterior_segment hf h hr' hlocal hp,show 2*(t+r/2-t) = r by ring] at hu'
  rw [exterior_segment hf h hr' hlocal hn,show 2*(t-r/2-t) = -r by ring,
    neg_smul,← sub_eq_add_neg] at hv'
  have hu₂ := pow_le_pow_left₀ (norm_nonneg _) hu' 2
  have hv₂ := pow_le_pow_left₀ (norm_nonneg _) hv' 2
  have hq := norm_parallelogram (X t) (r • P t)
  have h₀ := he.trans_eq (energy_conserved (hd.differentiable one_ne_zero) hm.pos h 0 t).symm
  rw [energy,hf _ hhi,div_one] at h₀
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr',mul_pow] at hq
  linarith [mul_pos (sq_pos_of_pos hr') h₀]

theorem initial_size (hm : Bounds m C) (hx : ‖(z 0).1‖ ≤ R)
    (he : |level m (z 0)| ≤ b) : ‖z 0‖ ≤ |R|+b*C+1 := by
  have hC := hm.cp
  have hb := (abs_nonneg _).trans he
  have hp := level_shell hm (z 0)
  unfold shell at hp
  have hu : ‖(z 0).2‖^2 ≤ b*C := hp.trans_le (mul_le_mul
    ((le_abs_self _).trans he) (hm.upper _) (hm.pos _).le hb)
  rw [Prod.norm_def]
  exact max_le (by linarith [le_abs_self R,mul_nonneg hb hC.le])
    (by nlinarith [abs_nonneg R,sq_nonneg (‖(z 0).2‖-1)])

theorem position_size (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hz : actual m z)
    (hx : ‖(z 0).1‖ ≤ R) (he : |level m (z 0)| ≤ b) (t : ℝ) :
    ‖z t‖ ≤ |R|+b*C+1 + outputCost C b*|t| := by
  have h := hz.exact hm hd t
  rw [h,corrected]
  apply (norm_add_le _ _).trans
  exact add_le_add (initial_size hm hx he)
    ((intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ =>
      hz.output_bound hm hd he s)).trans_eq (by rw [sub_zero]))

#print axioms actual_of_trajectory
#print axioms exits
#print axioms in_ball
#print axioms initial_size
#print axioms position_size
end Helmholtz.HourD.Flight
end
