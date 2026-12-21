import WaSurface

/-! Lemma 2.2. Differentiate the lower-order correction. The term involving
the coefficient is exactly first order. This avoids differentiating the
divergence of X as a separate expression. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)

variable {m f γ : Coef}

theorem trace_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (traceHess f) := by
  have h := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hf).2).2
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ (fderiv ℝ f) x (basisVec i) (basisVec i)) :=
    fun i ↦ (h.clm_apply contDiff_const).clm_apply contDiff_const
  unfold traceHess
  simp only [Fin.sum_univ_two]
  exact (hc 0).add (hc 1)

theorem weight_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ γ)
    (hm : ContDiff ℝ 1 m) (hp : ∀ x, 0 < m x) :
    ContDiff ℝ 1 (weight m f γ) := by
  have ht : ContDiff ℝ 1 (traceHess f) := (trace_smooth hf).of_le (by simp)
  exact ((ht.div hm (fun x ↦ (hp x).ne')).sub (hg.of_le (by simp))).div_const 2

theorem weight_deriv (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ γ)
    (hm : ContDiff ℝ 1 m) (hp : ∀ x, 0 < m x) (x y : Node) :
    fderiv ℝ (weight m f γ) x y =
      (fderiv ℝ (traceHess f) x y/m x -
        (traceHess f x/m x)*(fderiv ℝ m x y/m x) - fderiv ℝ γ x y)/2 := by
  have ht := along ((trace_smooth hf).differentiable (by simp)) x y
  have hg' := along (hg.differentiable (by simp)) x y
  have hm' := along (hm.differentiable one_ne_zero) x y
  have hw := along ((weight_smooth hf hg hm hp).differentiable one_ne_zero) x y
  have h := (((ht.fun_div hm' (hp _).ne').sub hg').div_const 2)
  rw [traverse_zero] at h
  have hpos := hp x
  exact (hw.unique h).trans (by field_simp)

def profileSize (f γ : Coef) (x : Node) :=
  ‖fderiv ℝ f x‖ + |traceHess f x| + ‖fderiv ℝ (traceHess f) x‖ +
    |γ x| + ‖fderiv ℝ γ x‖

theorem profile_bound (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ γ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Node, ‖x‖ ≤ R → profileSize f γ x ≤ B := by
  have h₁ := (contDiff_infty_iff_fderiv.mp hf).2.continuous
  have h₂ := (trace_smooth hf).continuous
  have h₃ := (contDiff_infty_iff_fderiv.mp (trace_smooth hf)).2.continuous
  have h₄ := (contDiff_infty_iff_fderiv.mp hg).2.continuous
  have h : Continuous (profileSize f γ) :=
    (((h₁.norm.add h₂.abs).add h₃.norm).add hg.continuous.abs).add h₄.norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Node) R).exists_bound_of_continuousOn
    h.continuousOn
  exact ⟨max B 0,le_max_right _ _,fun x hx ↦ (le_abs_self _).trans
    ((show |profileSize f γ x| ≤ B from by
      simpa only [Real.norm_eq_abs] using hB x (by simpa [Metric.mem_closedBall] using hx)).trans (le_max_left _ _))⟩

#print axioms trace_smooth
#print axioms weight_smooth
#print axioms weight_deriv
#print axioms profile_bound
end Helmholtz.WaveWindow.Control
end
