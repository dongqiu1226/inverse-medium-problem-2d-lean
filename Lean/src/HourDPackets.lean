import HourDWeighted

/-!
Resolvent of a superposition of oscillations with strictly outgoing
momenta. The packet estimate is uniform before the frequency
integration. Only the total L¹ mass of the superposition is used.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Radial (Profile)
open Helmholtz.Paper.Window (coneSymbol conePacket radialH carrier)
open Helmholtz.Direct.Comparison (freqKernel freqKernel_meas row_square volDisk)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.HourD (ClassicalFacts)

variable {H : Profile} {h E r B A : ℝ} {u : Plane × Plane → ℂ} {α : Plane → ℂ}

def superpose (u : Plane × Plane → ℂ) (h : ℝ) (α : Plane → ℂ) (y : Plane) :=
  ∫ η, conePacket u h η y * α η

theorem superpose_zero (hu : coneSymbol r B 1 u) (h : ℝ) (α : Plane → ℂ)
    {y : Plane} (hy : B ≤ ‖y‖) : superpose u h α y = 0 := by
  have hz (η : Plane) : u (y,η) = 0 := by
    by_contra hk
    exact hy.not_gt (hu.2 (y,η) (subset_closure hk)).2.2.1
  simp [superpose,conePacket,hz]

theorem compact_radial (c : ClassicalFacts H) (hh : 0 < h) (hE : 0 < E)
    (hB : 0 < B) (x : Plane) :
    Integrable ((ball B).indicator (outRadial H h E x)) := by
  let k := Real.sqrt E/h
  have hk : 0 < k := div_pos (Real.sqrt_pos.mpr hE) hh
  have hm : Measurable (fun y => freqKernel H k (x,y)) :=
    (freqKernel_meas c.relations hk).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun y => freqKernel H k (x,y)) (volDisk B) :=
    ((integrable_const (1:ℝ)).add (row_square c.nicholson c.relations hB hk x)).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun y => by
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖freqKernel H k (x,y)‖-1)])
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine (hi.const_mul ((E:ℂ)⁻¹)).congr ?_
  filter_upwards with y
  rw [freqKernel,← out_prefactor hh hE.le,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr hE.ne')]

theorem packet_kernel_integrable (c : ClassicalFacts H) (hh : 0 < h) (hE : 0 < E)
    (hB : 0 < B) (hu : coneSymbol r B 1 u) (hi : Integrable α) (hm : Measurable α)
    (x : Plane) :
    Integrable (fun p : Plane × Plane => outRadial H h E x p.1 *
      (conePacket u h p.2 p.1*α p.2)) ((volume : Measure Plane).prod volume) := by
  have hb := isCompact_closedBall (0:Plane) B
  obtain ⟨C,hC⟩ := (hb.prod hb).exists_bound_of_continuousOn hu.1.continuous.continuousOn
  have hc : Continuous (fun p : Plane × Plane => conePacket u h p.2 p.1) := by
    have hu' := hu.1.continuous
    unfold conePacket carrier
    exact (by fun_prop : Continuous (fun p : Plane × Plane =>
      Complex.exp (Complex.I*(inner ℝ p.1 p.2:ℂ)/(h:ℂ)))).mul hu'
  have ht := (compact_radial c hh hE hB x).norm.mul_prod hi.norm
  refine (ht.mul_const |C|).mono' (((out_measurable c hh E x).comp measurable_fst).mul
    (hc.measurable.mul (hm.comp measurable_snd))).aestronglyMeasurable ?_
  filter_upwards with p
  by_cases hp : u p = 0
  · simp only [conePacket,hp,mul_zero,zero_mul,norm_zero]
    positivity
  obtain ⟨h₁,_,h₂,_⟩ := hu.2 p (subset_closure hp)
  have ht' := hC p ⟨by simpa [Metric.mem_closedBall] using h₂.le,
    by simpa [Metric.mem_closedBall] using h₁⟩
  have hv : ‖carrier h p.2 p.1‖ = 1 := by
    simp [carrier,Complex.norm_exp,Complex.div_re]
  rw [conePacket,norm_mul,norm_mul,norm_mul,hv,one_mul,
    indicator_of_mem (mem_ball.mpr h₂)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ht'.trans (le_abs_self _)) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

theorem packet_superposition (c : ClassicalFacts H) (hh : 0 < h) (hE : 0 < E)
    (hB : 0 < B) (hu : coneSymbol r B 1 u) (hi : Integrable α) (hm : Measurable α)
    (x : Plane) (ha : ∀ η, ‖freeAction h 1 (radialH (H 0) E h) (conePacket u h η) x‖ ≤ A) :
    Integrable (fun y => outRadial H h E x y*superpose u h α y) ∧
    ‖freeAction h 1 (radialH (H 0) E h) (superpose u h α) x‖ ≤ A*(∫ η, ‖α η‖) := by
  let g (y η : Plane) := outRadial H h E x y * (conePacket u h η y*α η)
  have hg : Integrable (Function.uncurry g) ((volume : Measure Plane).prod volume) :=
    packet_kernel_integrable c hh hE hB hu hi hm x
  have he (y : Plane) : outRadial H h E x y*superpose u h α y = ∫ η, g y η := by
    rw [superpose,← integral_const_mul]
  constructor
  · simp_rw [he]
    exact hg.integral_prod_left
  change ‖∫ y, outRadial H h E x y*superpose u h α y‖ ≤ _
  simp_rw [he]
  rw [integral_integral_swap hg,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) ?_
  filter_upwards with η
  have he' : (∫ y, g y η) = freeAction h 1 (radialH (H 0) E h) (conePacket u h η) x * α η := by
    simp only [g,outRadial,freeAction,← mul_assoc,integral_mul_const]
  rw [he',norm_mul]
  exact mul_le_mul_of_nonneg_right (ha η) (norm_nonneg _)

#print axioms superpose_zero
#print axioms packet_superposition
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
