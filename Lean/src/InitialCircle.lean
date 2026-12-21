import SmoothConstruction

/-!
Appendix A. The initial outer circle is parametrized counterclockwise
once on [0,1]. The conformal metric need only be flat strictly outside
the radius. Continuity of the coefficient and its derivative supplies
the data on the circle itself, including the connection form.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff NNReal
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding

variable {n : Fn} {C ρ : ℝ}

theorem boundary_flat (hn : Coefficient n C) (hf : flatOutside n ρ)
    (hρ : 0 < ρ) {x : Plane} (hx : ‖x‖ = ρ) :
    n x = 1 ∧ fderiv ℝ n x = 0 := by
  let y := fun t : ℝ => (1+t) • x
  have hc : Continuous y := by unfold y; fun_prop
  have ht : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    simpa [y] using! ((hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
      (s := Ioi (0:ℝ))
  have hu (t : ℝ) (hp : 0 < t) : ρ < ‖y t‖ := by
    rw [show y t = (1+t) • x by rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1+t),hx]
    nlinarith
  have he : (fun t => n (y t)) =ᶠ[𝓝[>] 0] (fun _ => (1:ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact hf (y t) (hu t ht')
  have hv := ((hn.diff x).continuousAt.tendsto.comp ht).congr' he
  have hd : Continuous (fderiv ℝ n) := by
    let K : ℝ≥0 := ⟨C,hn.cp.le⟩
    have hl : LipschitzWith K (fderiv ℝ n) := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      simpa only [K,dist_eq_norm] using! hn.lip z w
    exact hl.continuous
  have hd' : (fun t => fderiv ℝ n (y t)) =ᶠ[𝓝[>] 0]
      (fun _ => (0 : Plane →L[ℝ] ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hx' := hu t ht'
    have he' : n =ᶠ[𝓝 (y t)] (fun _ => (1:ℝ)) := by
      filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hx')] with z hz
      exact hf z hz
    rw [he'.fderiv_eq]
    simp
  exact ⟨tendsto_nhds_unique hv tendsto_const_nhds,
    tendsto_nhds_unique ((hd.continuousAt.tendsto.comp ht).congr' hd') tendsto_const_nhds⟩

def circleX (ρ s : ℝ) := ρ*Real.cos (2*π*s)
def circleY (ρ s : ℝ) := ρ*Real.sin (2*π*s)
def circle (ρ s : ℝ) := pair (circleX ρ s) (circleY ρ s)
def angle (s : ℝ) := 2*π*s + π/2

theorem circle_norm (hρ : 0 < ρ) (s : ℝ) : ‖circle ρ s‖ = ρ := by
  apply (sq_eq_sq₀ (norm_nonneg _) hρ.le).mp
  rw [← real_inner_self_eq_norm_sq,pair_formula]
  simp [circle,pair,basis,circleX,circleY]
  linear_combination ρ^2 * Real.sin_sq_add_cos_sq (2*π*s)

theorem velocity (ρ s : ℝ) :
    HasDerivAt (circle ρ)
      (pair (ρ*(-Real.sin (2*π*s)*(2*π))) (ρ*(Real.cos (2*π*s)*(2*π)))) s := by
  have hu := (hasDerivAt_id' s).const_mul (2*π)
  have hv := ((hu.cos.const_mul ρ).smul_const (basis 0)).add
    ((hu.sin.const_mul ρ).smul_const (basis 1))
  convert hv using 1 <;> (try rfl)
  all_goals simp only [pair, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem velocity_norm (hρ : 0 < ρ) (s : ℝ) : ‖deriv (circle ρ) s‖ = 2*π*ρ := by
  rw [(velocity ρ s).deriv]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,pair_formula]
  simp [pair,basis]
  linear_combination (2*π*ρ)^2 * Real.sin_sq_add_cos_sq (2*π*s)

theorem angle_derivative (s : ℝ) : deriv angle s = 2*π := by
  simpa only [angle,mul_one] using!
    (((hasDerivAt_id' s).const_mul (2*π)).add_const (π/2)).deriv

theorem flat_log_direction (x y : ℝ) (hn : Coefficient n C)
    (hz : fderiv ℝ n (pair x y) = 0) :
    T (logFactor n) x y = 0 ∧ U (logFactor n) x y = 0 := by
  have hx : HasDerivAt (fun a => pair a y) (basis 0) x := by
    simpa only [pair,one_smul] using!
      ((hasDerivAt_id' x).smul_const (basis 0)).add_const (y • basis 1)
  have hy : HasDerivAt (fun b => pair x b) (basis 1) y := by
    simpa only [pair,one_smul] using!
      ((hasDerivAt_id' y).smul_const (basis 1)).const_add (x • basis 0)
  have hx' := (((hn.diff _).hasFDerivAt.comp_hasDerivAt x hx).log (hn.pos _).ne').div_const 2
  have hy' := (((hn.diff _).hasFDerivAt.comp_hasDerivAt y hy).log (hn.pos _).ne').div_const 2
  constructor
  · simpa [T,logFactor,Function.comp_def,hz] using! hx'.deriv
  · simpa only [U,logFactor,Function.comp_def,hz,zero_apply,zero_div] using! hy'.deriv

def density0 (n : Fn) (ρ s : ℝ) := Real.sqrt (n (circle ρ s))*‖deriv (circle ρ) s‖
def length0 (n : Fn) (ρ : ℝ) := (∫ s in (0:ℝ)..1, density0 n ρ s)/2
def curvature0 (n : Fn) (ρ s : ℝ) :=
  (deriv angle s + connection
    (T (logFactor n) (circleX ρ s) (circleY ρ s))
    (U (logFactor n) (circleX ρ s) (circleY ρ s))
    (deriv (circleX ρ) s) (deriv (circleY ρ) s)) / density0 n ρ s

theorem density_initial (hn : Coefficient n C) (hf : flatOutside n ρ)
    (hρ : 0 < ρ) (s : ℝ) : density0 n ρ s = 2*π*ρ := by
  rw [density0,(boundary_flat hn hf hρ (circle_norm hρ s)).1,Real.sqrt_one,
    one_mul,velocity_norm hρ]

theorem length_initial (hn : Coefficient n C) (hf : flatOutside n ρ)
    (hρ : 0 < ρ) : length0 n ρ = π*ρ := by
  unfold length0
  simp_rw [density_initial hn hf hρ]
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem curvature_initial (hn : Coefficient n C) (hf : flatOutside n ρ)
    (hρ : 0 < ρ) (s : ℝ) : curvature0 n ρ s = 1/ρ := by
  obtain ⟨h₁,h₂⟩ := flat_log_direction (circleX ρ s) (circleY ρ s) hn
    (boundary_flat hn hf hρ (circle_norm hρ s)).2
  rw [curvature0,h₁,h₂,angle_derivative,density_initial hn hf hρ,connection]
  have hp := Real.pi_pos
  field_simp
  <;> ring

#print axioms boundary_flat
#print axioms circle_norm
#print axioms velocity
#print axioms velocity_norm
#print axioms angle_derivative
#print axioms flat_log_direction
#print axioms density_initial
#print axioms length_initial
#print axioms curvature_initial

end Helmholtz.Concentration.Shortening.Rounding
end
