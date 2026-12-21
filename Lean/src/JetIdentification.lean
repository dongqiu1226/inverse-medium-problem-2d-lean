import JetSamples

/- The pointwise limit of the derivative coordinates is the actual
Fréchet derivative. This follows by passing the uniform Taylor estimate
to the limit before sending the spatial increment to zero. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {f : ℕ → Plane → ℝ} {C R : ℝ} {p : Plane → FirstJet}

theorem hasDerivative_of_quadratic {g : Plane → ℝ} {l : Plane →L[ℝ] ℝ}
    (hc : 0 < C) (x : Plane)
    (h : ∀ y, |g y-g x-l (y-x)| ≤ C*‖y-x‖^2) :
    HasFDerivAt g l x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ball_mem_nhds x (div_pos hε hc)] with y hy
  rw [mem_ball,dist_eq_norm] at hy
  have hs := (le_div_iff₀ hc).mp hy.le
  change ‖g y-g x-l (y-x)‖ ≤ ε*‖y-x‖
  rw [Real.norm_eq_abs]
  apply (h y).trans
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg (y-x))]

theorem coordinate_limit (hm : ∀ i, Coefficient (f i) C)
    (ha : ∀ x, Tendsto (fun i => evalJet (f i) x) atTop (𝓝 (p x))) (x : Plane) :
    HasFDerivAt (fun z => (p z).1) (p x).2 x := by
  apply hasDerivative_of_quadratic (hm 0).cp
  intro y
  have hlin : Tendsto (fun i => fderiv ℝ (f i) x (y-x)) atTop (𝓝 ((p x).2 (y-x))) :=
    by
      have hc : Continuous (fun T : Plane →L[ℝ] ℝ => T (y-x)) := continuous_id.clm_apply continuous_const
      exact hc.continuousAt.tendsto.comp (ha x).snd_nhds
  have hv := (((ha y).fst_nhds.sub (ha x).fst_nhds).sub hlin).abs
  exact le_of_tendsto hv (Eventually.of_forall fun i =>
    quadraticTaylor (hm i).cp.le (hm i).diff (hm i).lip x y)

theorem jet_limit_lip (hm : ∀ i, Coefficient (f i) C)
    (ha : ∀ x, Tendsto (fun i => evalJet (f i) x) atTop (𝓝 (p x))) (x y : Plane) :
    dist (p x) (p y) ≤ C*dist x y :=
  le_of_tendsto ((ha x).dist (ha y)) (Eventually.of_forall fun i => (hm i).jet_dist x y)

theorem jet_limit_coeff (hm : ∀ i, Coefficient (f i) C)
    (ha : ∀ x, Tendsto (fun i => evalJet (f i) x) atTop (𝓝 (p x))) :
    Coefficient (fun z => (p z).1) C := by
  have hp := (hm 0).cp
  have hd := coordinate_limit hm ha
  have hi (z : Plane) : 1/C ≤ (p z).1 := by
    apply ge_of_tendsto (ha z).fst_nhds
    exact Eventually.of_forall fun i => by
      change 1/C ≤ f i z
      rw [div_le_iff₀ hp,mul_comm]
      exact (div_le_iff₀ ((hm i).pos z)).mp ((hm i).inv z)
  have hpos (z : Plane) : 0 < (p z).1 := (by positivity : 0 < 1/C).trans_le (hi z)
  refine ⟨(hm 0).one,fun x => (hd x).differentiableAt,hpos,?_,?_,?_,?_⟩
  · intro z
    exact le_of_tendsto (ha z).fst_nhds (Eventually.of_forall fun i => (hm i).upper z)
  · intro z
    rw [div_le_iff₀ (hpos z),mul_comm]
    exact (div_le_iff₀ hp).mp (hi z)
  · intro z
    rw [(hd z).fderiv]
    exact le_of_tendsto (ha z).snd_nhds.norm (Eventually.of_forall fun i => (hm i).grad z)
  intro x y
  rw [(hd x).fderiv,(hd y).fderiv]
  exact le_of_tendsto ((ha x).snd_nhds.sub (ha y).snd_nhds).norm
    (Eventually.of_forall fun i => (hm i).lip x y)

theorem jet_limit_outside (hf : ∀ i, flatOutside (f i) R)
    (ha : ∀ x, Tendsto (fun i => evalJet (f i) x) atTop (𝓝 (p x)))
    (x : Plane) (hx : R < ‖x‖) : p x = (1,0) := by
  have hh : (fun i => evalJet (f i) x) = fun _ : ℕ => ((1,0) : FirstJet) := by
    funext i
    exact Prod.ext ((hf i) x hx) ((hf i).deriv hx)
  have h := ha x
  rw [hh] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

#print axioms hasDerivative_of_quadratic
#print axioms coordinate_limit
#print axioms jet_limit_lip
#print axioms jet_limit_coeff
#print axioms jet_limit_outside
end Helmholtz.Concentration.Virial
end
