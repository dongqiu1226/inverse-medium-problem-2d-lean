import NextB2Chain

/-! Bounded forward differences of the true angular integral.
All bounds are obtained before Fourier transformation. The limiting
derivative is only identified almost everywhere, as required by Lp. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput pull_up)
open Helmholtz.P1S5Kernel (direction)
open MeasureTheory Filter Set Metric
open scoped Real Topology ENNReal
set_option maxHeartbeats 2400000

variable {s : Survey} {a : Medium} {w : Phase} {k : Coefficients} {A L N : ℝ}
  {e : EndpointE s A}

def spatial (s : Survey) (a : Medium) (e : EndpointE s A) (w : Phase) (x : Plane) :=
  ∫ θ, trace s a e w x θ ∂circle

def step (n : ℕ) := 1/((n:ℝ)+1)
theorem step_pos (n : ℕ) : 0 < step n := by unfold step;positivity
theorem step_le (n : ℕ) : step n ≤ 1 := div_le_self zero_le_one (by simp)
theorem step_limit : Tendsto step atTop (𝓝[≠] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => (step_pos n).ne'⟩

def difference (f : Plane → ℝ) (j : Fin 2) (n : ℕ) (x : Plane) :=
  (step n)⁻¹ * (f (line j x (step n))-f x)

theorem trace_meas (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A) (hw : Joint w) :
    Measurable (Function.uncurry (trace s a e w)) :=
  ((out_cont s a).measurable.comp measurable_fst).mul
    (hw.measurable.comp (e.pt_meas.comp h.flow.phase.fst))

theorem spatial_meas (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A) (hw : Joint w) :
    Measurable (spatial s a e w) :=
  ((trace_meas h e hw).stronglyMeasurable.integral_prod_right' (ν:=circle)).measurable

theorem trace_int (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A) (hw : Joint w)
    (ht : periodic2 w (period s.b)) (x : Plane) : Integrable (trace s a e w x) circle := by
  obtain ⟨M,hm,hb⟩ := periodic_bound (survey_periodE s) hw ht
  refine (integrable_const (|weightOut s a x| * M)).mono'
    ((trace_meas h e hw).of_uncurry_left (x:=x)).aestronglyMeasurable ?_
  filter_upwards with θ
  rw [trace,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)

theorem spatial_ae (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A) (hw : Joint w) :
    (fun x => (spatial s a e w x:ℂ)) =ᵐ[volume] rawBack s a (e.read w) := by
  obtain ⟨T,hh⟩ := flight_exists h
  have he := pull_up hh le_rfl _ (e.values hw)
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp he] with x hx
  rw [rawBack_eq,spatial]
  by_cases hz : x ∈ ball (0:Plane) s.b
  · rw [angularE,integral_congr_ae (hx hz),← integral_const_mul]
    rfl
  have hn := (mid_lt s).le.trans (s.hb.le.trans (show s.b ≤ ‖x‖ by simpa [mem_ball] using hz))
  simp [trace,weightOut,cut_zero hn]

theorem trace_at (h : Motion s a e k) (hw : firstRegular w)
    (ht : periodic2 w (period s.b)) (j : Fin 2) (x : Plane) (θ t : ℝ) :
    HasDerivAt (fun u => trace s a e w (line j x u) θ)
      (row s a e k w j (line j x t) θ) t := by
  have hd := trace_deriv h hw ht j (line j x t) θ
  have hu : HasDerivAt (fun u => u-t) (1:ℝ) t := (hasDerivAt_id' t).sub_const _
  have hl : HasDerivAt (fun u => trace s a e w (line j (line j x t) u) θ)
      (row s a e k w j (line j x t) θ) (t-t) := by rwa [sub_self]
  have he (u : ℝ) : line j (line j x t) (u-t) = line j x u := by
    unfold line
    rw [add_assoc,← add_smul,add_sub_cancel]
  simpa only [Function.comp_def,he,mul_one] using! hl.comp (h:=fun u => u - t) t hu

theorem difference_bound (h : Motion s a e k) (hw : firstRegular w)
    (ht : periodic2 w (period s.b)) (hb : ∀ j q x, |density s e k w j q x| ≤ N)
    (j : Fin 2) (n : ℕ) (x : Plane) (θ : ℝ) :
    ‖difference (fun y => trace s a e w y θ) j n x‖ ≤ N := by
  have hv := trace_at h hw ht j x θ
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope
    (fun t => trace s a e w (line j x t) θ)
    (fun t => row s a e k w j (line j x t) θ) (step_pos n)
    (fun t _ => (hv t).continuousAt.continuousWithinAt) (fun t _ => hv t)
  rw [sub_zero,show line j x 0 = x by simp [line],div_eq_inv_mul] at he
  rw [difference,← he,Real.norm_eq_abs]
  exact hb _ _ _

theorem angular_limit (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hM : Motion s a e k)
    (hw : firstRegular w) (ht : periodic2 w (period s.b))
    (hn : 0 ≤ N) (hb : ∀ j q x, |density s e k w j q x| ≤ N)
    (j : Fin 2) (x : Plane) :
    (∀ n, ‖difference (spatial s a e w) j n x‖ ≤ circle.real univ * N) ∧
    Tendsto (fun n => difference (spatial s a e w) j n x) atTop
      (𝓝 (∫ θ, row s a e k w j x θ ∂circle)) := by
  let F := fun n θ => difference (fun y => trace s a e w y θ) j n x
  have he (n) : difference (spatial s a e w) j n x = ∫ θ, F n θ ∂circle := by
    rw [difference,spatial,spatial,← integral_sub (trace_int h e hw.1 ht _)
      (trace_int h e hw.1 ht _),← integral_const_mul]
    rfl
  have hm (n : ℕ) : AEStronglyMeasurable (F n) circle :=
    (((trace_int h e hw.1 ht _).sub
      (trace_int h e hw.1 ht _)).const_mul _).aestronglyMeasurable
  have hle (n : ℕ) : ∀ᵐ θ ∂circle, ‖F n θ‖ ≤ N :=
    Eventually.of_forall (difference_bound hM hw ht hb j n x)
  simp_rw [he]
  constructor
  · intro n
    exact (norm_integral_le_of_norm_le (integrable_const N) (hle n)).trans_eq
      (by rw [integral_const,smul_eq_mul])
  refine tendsto_integral_of_dominated_convergence (fun _ => N) hm (integrable_const N) hle ?_
  filter_upwards with θ
  have hd := (hasDerivAt_iff_tendsto_slope.mp (trace_deriv hM hw ht j x θ)).comp step_limit
  refine hd.congr ?_
  intro n
  simp [Function.comp_def,F,difference,slope_def_module,line]

end Helmholtz.Simple.Upper.HalfOrder
end
