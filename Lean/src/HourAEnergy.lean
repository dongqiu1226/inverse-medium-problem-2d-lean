import HourALoss
import ScPositiveRows

/-!
The energy representative of each retained angular correction. Only
positive-frequency continuity is used. The cuts at radius L are removed
by converting spatial integration to the restricted measure before the
continuity argument. The resulting L² vector is defined by MemLp.toLp.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open MeasureTheory Set Filter Metric
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open scoped Real ComplexConjugate

variable {a b h L : ℝ} {s t : ResolvingRows}
    {m q : Plane → ℝ} {W : Kernel} {χ : ℝ → ℝ} {z : Signal}

theorem at_energy (ha : 0 < a) (hh : 0 < h) (hs : positiveRows s) :
    Continuous (fun p : ℝ × Plane => s (lowerCut a h p.1) p.2) := by
  have hc : Continuous (fun p : ℝ × Plane => (p.2,lowerCut a h p.1)) := by
    unfold lowerCut
    fun_prop
  exact continuous_iff_continuousAt.mpr (fun p =>
    (hs (p.2,lowerCut a h p.1) (lower_positive ha hh p.1)).comp (f := fun p : ℝ × Plane => (p.2,lowerCut a h p.1)) (x := p) hc.continuousAt)

theorem transport_disk_formula (K : SpatialKernel) (u : RowFamily) (x : Plane) (L : ℝ) :
    transportRow K (diskRow L u) x =
      ∫ y in closedBall (0:Plane) L, conj (K x y) • u y := by
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : ‖y‖ ≤ L
  · rw [Set.indicator_of_mem (mem_closedBall.mpr (by simpa using hy)),disk_eval hy]
  · rw [Set.indicator_of_notMem (by simpa only [mem_closedBall,dist_zero_right] using hy),
      disk_zero hy,smul_zero]

theorem energy_row (ha : 0 < a) (hh : 0 < h) (hs : positiveRows s)
    (hK : joint (fun E => lowKernel E m q (W E))) (L : ℝ) :
    Continuous (fun p : ℝ × Plane =>
      transportRow (lowKernel p.1 m q (W p.1)) (diskRow L (s (lowerCut a h p.1))) p.2) := by
  simp_rw [transport_disk_formula]
  let F := fun p : ℝ × Plane => fun y => conj (lowKernel p.1 m q (W p.1) p.2 y) •
    s (lowerCut a h p.1) y
  have hc : Continuous (Function.uncurry F) :=
    (continuous_star.comp (hK.comp (by fun_prop :
      Continuous (fun p : (ℝ × Plane) × Plane => (p.1.1,p.1.2,p.2))))).smul
        ((at_energy ha hh hs).comp (by fun_prop :
          Continuous (fun p : (ℝ × Plane) × Plane => (p.1.1,p.2))))
  exact continuous_parametric_integral_of_continuous hc (isCompact_closedBall _ _)

theorem ordered_cont (rev : Bool) :
    Continuous (fun p : CircleL2 × CircleL2 => inOrder rev p.1 p.2) := by
  cases rev
  · exact (continuous_const (y := ((2*Real.pi:ℝ):ℂ)⁻¹)).smul tensor_continuous
  · exact (continuous_const (y := ((2*Real.pi:ℝ):ℂ)⁻¹)).smul (tensor_continuous.comp (continuous_snd.prodMk continuous_fst))

theorem disk_order_integral (rev : Bool) (r u : RowFamily) {c : Plane → ℂ}
    (hz : (z : Plane → ℂ) =ᵐ[volume] c) (L : ℝ) :
    orderedInteraction rev (diskRow L r) (diskRow L u) z =
      ∫ x in closedBall (0:Plane) L, c x • inOrder rev (r x) (u x) := by
  have he : orderedInteraction rev (diskRow L r) (diskRow L u) z =
      ∫ x : Plane, z x • inOrder rev (diskRow L r x) (diskRow L u x) := by cases rev <;> rfl
  rw [he,← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases hy : ‖x‖ ≤ L
  · rw [Set.indicator_of_mem (mem_closedBall.mpr (by simpa using hy)),hx,disk_eval hy,disk_eval hy]
  · have ho : inOrder rev 0 0 = 0 := by
      have h' : angularPair 0 0 = 0 := norm_eq_zero.mp (by rw [angular_pair_norm]; simp)
      cases rev <;> exact h'
    rw [Set.indicator_of_notMem (by simpa only [mem_closedBall,dist_zero_right] using hy),
      disk_zero hy,disk_zero hy,ho,smul_zero]

set_option maxHeartbeats 800000 in
theorem low_lift (rev : Bool) (ha : 0 < a) (hh : 0 < h) (hs : positiveRows s)
    (ht : positiveRows t) (hK : joint (fun E => lowKernel E m q (W E)))
    (hχ : Continuous χ) {c : Plane → ℂ} (hc : Continuous c)
    (hz : (z : Plane → ℂ) =ᵐ[volume] c) (L b : ℝ) :
    ∃ Y : BandData a b, ∀ᵐ E ∂bandMeasure a b, Y E = lowAngular rev L h χ m q W s t z E := by
  let u := fun p : ℝ × Plane => transportRow (lowKernel p.1 m q (W p.1))
    (diskRow L (s (lowerCut a h p.1))) p.2
  let F := fun E x => c x • inOrder rev (u (E,x)) (t (lowerCut a h E) x)
  let f := fun E => (χ E:ℂ) • ∫ x in closedBall (0:Plane) L, F E x
  have hf : Continuous (Function.uncurry F) :=
    (hc.comp continuous_snd).smul ((ordered_cont rev).comp
      ((energy_row ha hh hs hK L).prodMk (at_energy ha hh ht)))
  have hcf : Continuous f := (Complex.continuous_ofReal.comp hχ).smul
    (continuous_parametric_integral_of_continuous hf (isCompact_closedBall _ _))
  have hm : MemLp f 2 (bandMeasure a b) :=
    (memLp_two_iff_integrable_sq_norm hcf.aestronglyMeasurable).mpr
      ((hcf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  refine ⟨hm.toLp f,?_⟩
  have hE : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hm.coeFn_toLp,hE] with E he hE'
  rw [he,lowAngular,lowRow,disk_order_integral rev _ _ hz]
  simp only [f,F,u,lowerCut,max_eq_right hE'.1]

end Helmholtz.Nontrapping.ShellGain.Causal
end
