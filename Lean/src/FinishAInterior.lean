import FinishARecombine

/-! Support in the ordinary compact-symbol calculus. All derivatives
of an amplitude vanish off the closed ball containing its support.
The smooth scalar factor is unrestricted there. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test Helmholtz.P1S4Exterior
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {a b q : Pair → ℝ} {R : ℝ} {z : Pair}

theorem smooth_dx (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (dx a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply (contDiffAt_piLp 2).mpr
  intro i
  have he : (fun w => dx a w i) = dir (axis i,0) a :=
    funext fun w => (components ha w i).1
  rw [he]
  exact (dir_smooth ha _).contDiffAt

theorem smooth_dp (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (dp a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply (contDiffAt_piLp 2).mpr
  intro i
  have he : (fun w => dp a w i) = dir (0,axis i) a :=
    funext fun w => (components ha w i).2
  rw [he]
  exact (dir_smooth ha _).contDiffAt

theorem smooth_profile {m : Plane → ℝ} (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (f : 𝓢(ℝ,ℂ)) : ContDiff ℝ ∞ ((fun t => (f t).re) ∘ reciprocal m) := by
  have h₁ : ContDiff ℝ ∞ (fun z : Pair => m z.1) := hm.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun z : Pair => ‖z.2‖^2) := contDiff_snd.norm_sq ℝ
  have hr : ContDiff ℝ ∞ (reciprocal m) := h₁.div (h₁.add h₂)
    (fun z => (add_pos_of_pos_of_nonneg (hp z.1) (sq_nonneg _)).ne')
  exact (Complex.reCLM.contDiff.comp f.smooth').comp hr

theorem trace_smooth (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (mixedTrace a) := by
  have he : mixedTrace a = fun z => ∑ i : Fin 2, dir (axis i,0) (dir (0,axis i) a) z := rfl
  rw [he]
  exact ContDiff.sum (fun i _ => dir_smooth (dir_smooth ha _) _)

theorem exterior (ha : Limited R a) (hz : R < ‖z‖) : fderiv ℝ a z = 0 := by
  have h : a =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hz)] with w hw
    exact ha.vanish w hw
  rw [h.fderiv_eq]
  simp

theorem limited_dir (ha : Limited R a) (v : Pair) : Limited R (dir v a) :=
  ⟨dir_smooth ha.smooth v,fun z hz => by rw [dir,exterior ha hz,ContinuousLinearMap.zero_apply]⟩

theorem limited_trace (ha : Limited R a) : Limited R (mixedTrace a) := by
  refine ⟨trace_smooth ha.smooth,?_⟩
  intro z hz
  change ∑ i : Fin 2, dir (axis i,0) (dir (0,axis i) a) z = 0
  exact Finset.sum_eq_zero (fun i _ => (limited_dir (limited_dir ha _) _).vanish z hz)

theorem limited_adj (ha : Limited R a) (hb : ContDiff ℝ ∞ b) :
    Limited R (adjointTerm a b) := by
  refine ⟨((trace_smooth ha.smooth).mul hb).add
    ((smooth_dp ha.smooth).inner ℝ (smooth_dx hb)),?_⟩
  intro z hz
  have he : dp a z = 0 := by
    ext i
    rw [(components ha.smooth z i).2,(limited_dir ha _).vanish _ hz]
    <;> rfl
  rw [adjointTerm,(limited_trace ha).vanish _ hz,he,zero_mul,inner_zero_left,add_zero]

theorem pin (ha : Limited R a) (hq : ContDiff ℝ ∞ q) : Limited R (q*a) := by
  rw [mul_comm]
  exact ha.mul hq

theorem offset (ha : ContDiff ℝ ∞ a) (c : ℝ) (z : Pair) :
    fderiv ℝ (plusConstant c a) z = fderiv ℝ a z :=
  ((ha.differentiable (by simp) z).hasFDerivAt.const_add c).fderiv

theorem offset_gradient (ha : ContDiff ℝ ∞ a) (c : ℝ) (z : Pair) :
    dx (plusConstant c a) z = dx a z ∧ dp (plusConstant c a) z = dp a z := by
  constructor
  · ext i
    rw [(components (plus_constant ha c) z i).1,(components ha z i).1,dir,dir,offset ha]
  ext i
  rw [(components (plus_constant ha c) z i).2,(components ha z i).2,dir,dir,offset ha]

theorem offset_trace (ha : ContDiff ℝ ∞ a) (c : ℝ) :
    mixedTrace (plusConstant c a) = mixedTrace a := by
  funext z
  simp only [mixedTrace,offset ha]

theorem offset_adj (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (u v : ℝ) :
    adjointTerm (plusConstant u a) (plusConstant v b) =
      adjointTerm a b + v • mixedTrace a + u • (0 : Pair → ℝ) := by
  funext z
  rw [adjointTerm,offset_trace ha,(offset_gradient ha u z).2,(offset_gradient hb v z).1]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,adjointTerm,plusConstant,smul_eq_mul]
  ring

end Helmholtz.StaticConstruction.Standard.Fixed
end
