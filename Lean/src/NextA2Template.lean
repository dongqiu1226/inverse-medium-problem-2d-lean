import NextA2Pad
import ScSliceMoment

/-! Parameter-dependent Fourier profiles for Proposition 4.1, lines
1280–1282. V contains the two scalar coefficient values and the base
point. Differentiating in V costs no derivatives of the medium.
The same dominating function controls every difference quotient. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open Helmholtz.Nontrapping.EscapeGraph
open scoped ContDiff Topology Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Template (F : V × Plane → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ F
  compact : HasCompactSupport F

namespace Template
variable {F : V × Plane → ℂ}

def fiber (F : V × Plane → ℂ) (u : V) (p : Plane) := F (u,p)
def inv (F : V × Plane → ℂ) (u : V) (z : Plane) := inverseIntegral (fiber F u) z
def momentumDerivative (F : V × Plane → ℂ) (v : Plane) (p : V × Plane) :=
  fderiv ℝ F p ((0:V),v)

theorem fiber_smooth (h : Template F) (u : V) : ContDiff ℝ ∞ (fiber F u) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem fiber_compact (h : Template F) (u : V) : HasCompactSupport (fiber F u) := by
  have hc := h.compact.isCompact.image continuous_snd
  apply HasCompactSupport.intro hc
  intro p hp
  by_contra hn
  exact hp ⟨(u,p),subset_tsupport _ (show F (u,p) ≠ 0 from hn),rfl⟩

theorem momentum (h : Template F) (v : Plane) : Template (momentumDerivative F v) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := h.smooth.fderiv_right (by simp)
  refine ⟨hd.clm_apply contDiff_const,?_⟩
  have hk : HasCompactSupport (fderiv ℝ F) := h.compact.fderiv ℝ
  apply HasCompactSupport.intro hk.isCompact
  intro p hp
  rw [momentumDerivative,image_eq_zero_of_notMem_tsupport hp] <;> rfl

theorem fiber_derivative (h : Template F) (u : V) (v : Plane) :
    fiber (momentumDerivative F v) u = directional v (fiber F u) := by
  funext p
  have hp : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have ha : HasDerivAt (fun t : ℝ => (u,p+t • v)) ((0:V),v) 0 :=
    (hasDerivAt_const (0:ℝ) u).prodMk hp
  have hb := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) ha
  have hc := along_direction (h.fiber_smooth u) p v 0
  simpa only [zero_smul,add_zero,fiber,momentumDerivative] using hb.unique hc

theorem inv_derivative (h : Template F) (u : V) (v z : Plane) :
    inv (momentumDerivative F v) u z = -phaseRate z v * inv F u z := by
  rw [inv,h.fiber_derivative,inverse_direction (h.fiber_smooth u) (h.fiber_compact u)] <;> rfl

theorem bounds (h : Template F) :
    ∃ b : Plane → ℝ, Integrable b ∧ (∀ p, 0 ≤ b p) ∧
      (∀ u p, ‖fiber F u p‖ ≤ b p) ∧
      ∀ u v p, ‖fiber F u p - fiber F v p‖ ≤ b p * ‖u-v‖ := by
  classical
  let K := Prod.snd '' tsupport F
  have hk : IsCompact K := h.compact.isCompact.image continuous_snd
  obtain ⟨x,hx⟩ := h.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport h.compact.norm
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := h.smooth.fderiv_right (by simp)
  have hf : HasCompactSupport (fderiv ℝ F) := h.compact.fderiv ℝ
  obtain ⟨y,hy⟩ := hd.continuous.norm.exists_forall_ge_of_hasCompactSupport hf.norm
  let C := ‖F x‖+‖fderiv ℝ F y‖
  have hc : 0 ≤ C := by unfold C; positivity
  have hz (p : Plane) (hp : p ∉ K) (u : V) : fiber F u p = 0 := by
    by_contra hn
    exact hp ⟨(u,p),subset_tsupport _ (show F (u,p) ≠ 0 from hn),rfl⟩
  refine ⟨K.indicator (fun _ => C), (integrable_indicator_iff hk.measurableSet).mpr
    (continuous_const.continuousOn.integrableOn_compact hk),?_,?_,?_⟩
  · intro p
    by_cases hp : p ∈ K <;> simp [hp,hc]
  · intro u p
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp]
      exact (hx _).trans (le_add_of_nonneg_right (norm_nonneg _))
    simp [hz p hp u,hp]
  intro u v p
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp]
    have hu := (convex_univ : Convex ℝ (univ : Set (V × Plane))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => h.smooth.differentiable (by simp) z)
      (fun z _ => (hy z).trans (show ‖fderiv ℝ F y‖ ≤ C from
        le_add_of_nonneg_left (norm_nonneg _))) (mem_univ (v,p)) (mem_univ (u,p))
    change ‖fiber F u p - fiber F v p‖ ≤ C * ‖(u-v,p-p)‖ at hu
    simpa only [sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using hu
  simp [hz p hp,hp]

theorem joint (h : Template F) : Continuous (Function.uncurry (inv F)) := by
  obtain ⟨b,hb,_,h₀,_⟩ := h.bounds
  rw [continuous_iff_continuousAt]
  intro z
  unfold ContinuousAt Function.uncurry inv inverseIntegral
  refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
  · refine Eventually.of_forall fun u => ?_
    exact ((phase_cont _).mul (h.fiber_smooth _).continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun u => Eventually.of_forall fun p => ?_
    rw [norm_mul,phase_norm,one_mul]
    exact h₀ _ _
  refine Eventually.of_forall fun p => ?_
  have hf : Continuous (fun u : V × Plane => F (u.1,p)) :=
    h.smooth.continuous.comp (continuous_fst.prodMk continuous_const)
  have hp : Continuous (fun u : V × Plane => posPhase u.2 p) := by
    unfold posPhase
    fun_prop
  exact (hp.mul hf).continuousAt

theorem integrable (h : Template F) (u : V) (z : Plane) :
    Integrable (fun p => posPhase z p * fiber F u p) :=
  ((phase_cont z).mul (h.fiber_smooth u).continuous).integrable_of_hasCompactSupport
    (phase_compact (h.fiber_compact u) z)

theorem zeroth (h : Template F) :
    ∃ C : ℝ, 0 < C ∧ (∀ u z, ‖inv F u z‖ ≤ C) ∧
      ∀ u v z, ‖inv F u z - inv F v z‖ ≤ C*‖u-v‖ := by
  obtain ⟨b,hb,hp,h₀,h₁⟩ := h.bounds
  have hm : 0 ≤ ∫ p, b p := integral_nonneg hp
  refine ⟨(∫ p, b p)+1,by positivity,?_,?_⟩
  · intro u z
    refine (norm_integral_le_of_norm_le hb ?_).trans (le_add_of_nonneg_right zero_le_one)
    filter_upwards with p
    rw [norm_mul,phase_norm,one_mul]
    exact h₀ _ _
  intro u v z
  rw [inv,inv,inverseIntegral,inverseIntegral,← integral_sub (h.integrable u z) (h.integrable v z)]
  refine (norm_integral_le_of_norm_le (hb.mul_const ‖u-v‖) ?_).trans ?_
  · filter_upwards with p
    rw [← mul_sub,norm_mul,phase_norm,one_mul]
    exact h₁ _ _ _
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end Template
end Helmholtz.Nontrapping.ShellGain.Arc
end
