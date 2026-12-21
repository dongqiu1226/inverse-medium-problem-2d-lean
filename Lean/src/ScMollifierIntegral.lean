import ScTranslation

/-!
Section 4, lines 772–787. C. Pass the signed two-radius stencil
through the exact Fourier integral for n-1. The radius is fixed
throughout each integral and no false claim n ∈ L² is involved.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


structure DiskData (n : Plane → ℝ) (D R : ℝ) : Prop where
  cont : Continuous n
  bound : ∀ x, |n x| ≤ D
  exterior : ∀ x, R < ‖x‖ → n x = 1

def diskMajorant (B R : ℝ) :=
  (Metric.closedBall (0 : Plane) R).indicator fun _ => B

theorem disk_integrable (B R : ℝ) : Integrable (diskMajorant B R) := by
  have hi : IntegrableOn (fun _ : Plane => B) (Metric.closedBall 0 R) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact hi.integrable_indicator measurableSet_closedBall

theorem disk_bound {f : Plane → ℂ} {B R : ℝ} (hf : ∀ x, ‖f x‖ ≤ B)
    (hs : ∀ x, R < ‖x‖ → f x = 0) (x : Plane) : ‖f x‖ ≤ diskMajorant B R x := by
  unfold diskMajorant
  by_cases hx : x ∈ Metric.closedBall (0:Plane) R
  · rw [indicator_of_mem hx]
    exact hf x
  · rw [indicator_of_notMem hx,hs x (by simpa [Metric.mem_closedBall] using hx),norm_zero]

theorem disk_signal {f : Plane → ℂ} {B R : ℝ}
    (hm : AEStronglyMeasurable f (volume : Measure Plane)) (hf : ∀ x, ‖f x‖ ≤ B)
    (hs : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable f ∧ ∃ v : Signal, (fun x => v x) =ᵐ[volume] f := by
  have hi : Integrable f := (disk_integrable B R).mono' hm
    (Filter.Eventually.of_forall (disk_bound hf hs))
  have hl : MemLp f 2 (volume : Measure Plane) := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine (hi.norm.const_mul B).mono' (hm.norm.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)
  exact ⟨hi,hl.toLp f,hl.coeFn_toLp⟩

variable {n : Plane → ℝ} {D R r : ℝ}
variable {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem data_signal (hn : DiskData n D R) :
    Integrable (profile n) ∧ ∃ v : Signal, (fun x => v x) =ᵐ[volume] profile n := by
  have hc : Continuous (profile n) := Complex.continuous_ofReal.comp
    (hn.cont.sub continuous_const)
  refine disk_signal (R := R) (B := D+1) hc.aestronglyMeasurable ?_ ?_
  · intro x
    rw [profile,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hn.bound x) (by norm_num))
  · intro x hx
    simp [profile,hn.exterior x hx]

theorem stencil_bound (hn : DiskData n D R) (x d : Plane) :
    |stencil n x d| ≤ 2*D := by
  have hc (e : Plane) : -D ≤ central n x e ∧ central n x e ≤ D := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hn.bound (x+e))
    obtain ⟨he,hf⟩ := abs_le.mp (hn.bound (x-e))
    unfold central
    constructor <;> linarith
  have ha := hc d
  have hb := hc ((1/2 : ℝ) • d)
  unfold stencil
  rw [abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem stencil_exterior (hn : DiskData n D R) {d x : Plane}
    (hd : ‖d‖ ≤ r) (hx : R + r < ‖x‖) : stencil n x d = 1 := by
  have local_one {e : Plane} (he : ‖e‖ ≤ r) :
      n (x + e) = 1 ∧ n (x - e) = 1 := by
    constructor
    · apply hn.exterior
      linarith [norm_add_le (x + e) (-e),show ‖x + e + -e‖ = ‖x‖ by simp,norm_neg e]
    · apply hn.exterior
      linarith [norm_add_le (x - e) e,show ‖x - e + e‖ = ‖x‖ by simp]
  have hh : ‖(1/2:ℝ) • d‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [norm_nonneg d]
  exact stencil_constant (local_one hd).1 (local_one hd).2
    (local_one hh).1 (local_one hh).2


theorem stencil_integrable (hn : DiskData n D R) (r : ℝ) (x : Plane) :
    Integrable (fun y => stencil n x (r • y)) μ := by
  refine (integrable_const (2*D)).mono'
    (stencil_continuous hn.cont x r).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact stencil_bound hn x _

theorem mollify_profile (hn : DiskData n D R) (r : ℝ) (x : Plane) :
    profile (mollify μ r n) x = ∫ y, profile (fun z => stencil n z (r • y)) x ∂μ := by
  unfold profile mollify
  rw [integral_complex_ofReal,integral_sub (stencil_integrable hn r x) (integrable_const _)]
  simp

theorem smooth_signal (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hn : DiskData n D R) (hr : 0 ≤ r) :
    Integrable (profile (mollify μ r n)) ∧
      ∃ v : Signal, (fun x => v x) =ᵐ[volume] profile (mollify μ r n) := by
  have hm : Continuous (fun p : Plane × Plane => stencil n p.1 (r • p.2)) := by
    have := hn.cont
    unfold stencil central
    fun_prop
  have hc : StronglyMeasurable (mollify μ r n) := hm.stronglyMeasurable.integral_prod_right'
  have hp : StronglyMeasurable (profile (mollify μ r n)) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable (hc.sub stronglyMeasurable_const)
  refine disk_signal (R := R+r) (B := 2*D+1) hp.aestronglyMeasurable ?_ ?_
  · intro x
    have ht : |mollify μ r n x| ≤ 2*D := by
      have hi := stencil_integrable (μ := μ) hn r x
      have hb := (norm_integral_le_integral_norm (μ := μ)
        (fun y => stencil n x (r • y))).trans (integral_mono_ae hi.norm
          (integrable_const (2*D)) (Filter.Eventually.of_forall fun y => by
            change ‖stencil n x (r • y)‖ ≤ 2*D
            rw [Real.norm_eq_abs]
            exact stencil_bound hn x _))
      simpa [mollify,Real.norm_eq_abs] using hb
    rw [profile,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add ht (by norm_num))
  · intro x hx
    simp [profile,mollify_exterior hμ hr hn.exterior hx]

theorem joint_integrable (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hn : DiskData n D R)
    (hr : 0 ≤ r) (ξ : Plane) :
    Integrable (fun p : Plane × Plane =>
      conj (posPhase p.1 ξ) * profile (fun z => stencil n z (r • p.2)) p.1)
      (volume.prod μ) := by
  let F := fun p : Plane × Plane =>
    conj (posPhase p.1 ξ) * profile (fun z => stencil n z (r • p.2)) p.1
  have hf : Continuous F := by
    have := hn.cont
    unfold F posPhase profile stencil central
    fun_prop
  let g := diskMajorant (2*D+1) (R+r)
  have hg : Integrable g := disk_integrable _ _
  have hb (y : Plane) (hy : ‖y‖ ≤ 1) (x : Plane) : ‖F (x,y)‖ ≤ g x := by
    refine disk_bound (f := fun u => F (u,y)) (R := R+r) (B := 2*D+1) ?_ ?_ x
    · intro z
      simp only [F,norm_mul,Complex.norm_conj,phase_unit,one_mul,
        profile,Complex.norm_real,Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (stencil_bound hn z _) (by norm_num))
    · intro z hz
      have hd : ‖r • y‖ ≤ r := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
        exact mul_le_of_le_one_right hr hy
      simp only [F,profile,stencil_exterior hn hd hz,sub_self,Complex.ofReal_zero,mul_zero]
  refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [hμ] with y hy
    have hc : Continuous (fun x => F (x,y)) :=
      hf.comp (continuous_id.prodMk continuous_const)
    exact hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (hb y hy))
  · have hi : Integrable (fun _ => ∫ x, g x) μ := integrable_const _
    refine hi.mono_nonneg (hf.stronglyMeasurable.norm.integral_prod_left'
      (μ := volume)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards [hμ] with y hy
    have hc : Continuous (fun x => F (x,y)) :=
      hf.comp (continuous_id.prodMk continuous_const)
    have hfy := hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (hb y hy))
    exact integral_mono hfy.norm hg (hb y hy)


/-- Full Fourier identification before any L² estimate. -/
theorem direct_mollify (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hn : DiskData n D R)
    (hr : 0 ≤ r) (ξ : Plane) :
    direct (profile (mollify μ r n)) ξ =
      (smoothSymbol μ r ξ : ℂ) * direct (profile n) ξ := by
  let F := fun (x y : Plane) =>
    conj (posPhase x ξ) * profile (fun z => stencil n z (r • y)) x
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := joint_integrable hμ hn hr ξ
  calc
    _ = ∫ x, ∫ y, F x y ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [mollify_profile hn,← integral_const_mul]
    _ = ∫ y, (∫ x, F x y) ∂μ := integral_integral_swap hi
    _ = ∫ y, (stencilMultiplier (multiplierArgument r ξ y) : ℂ) * direct (profile n) ξ ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      exact direct_stencil (data_signal hn).1 r y ξ
    _ = _ := by rw [integral_mul_const,integral_complex_ofReal,smoothSymbol]

def ForwardCompact : Prop :=
  ∀ f : Plane → ℂ, Integrable f → ∀ u : Signal, (fun x => u x) =ᵐ[volume] f →
    (fun ξ => physicalFrame u ξ) =ᵐ[volume] direct f

theorem mollify_transform (hf : ForwardCompact) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hn : DiskData n D R) (hr : 0 ≤ r)
    {u v : Signal} (hu : (fun x => u x) =ᵐ[volume] profile n)
    (hv : (fun x => v x) =ᵐ[volume] profile (mollify μ r n)) :
    ∀ᵐ ξ ∂(volume : Measure Plane), physicalFrame (v-u) ξ =
      ((smoothSymbol μ r ξ - 1 : ℝ) : ℂ) * physicalFrame u ξ := by
  rw [map_sub]
  filter_upwards [hf _ (data_signal hn).1 u hu,hf _ (smooth_signal hμ hn hr).1 v hv,
    Lp.coeFn_sub (physicalFrame v) (physicalFrame u)] with ξ h₁ h₂ h₃
  rw [h₃,Pi.sub_apply,h₁,h₂,direct_mollify hμ hn hr]
  push_cast
  ring

#print axioms disk_integrable
#print axioms disk_bound
#print axioms disk_signal
#print axioms data_signal
#print axioms stencil_bound
#print axioms stencil_exterior
#print axioms stencil_integrable
#print axioms mollify_profile
#print axioms smooth_signal
#print axioms joint_integrable
#print axioms direct_mollify
#print axioms mollify_transform

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
