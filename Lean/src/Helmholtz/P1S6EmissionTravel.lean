import Helmholtz.P1S6Divide

/-! Lemma 6.3, lines 2513–2555. Class C. Smooth extension of the outgoing distance phase and its exact derivative off the diagonal. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

def travel (u : E) := ‖u‖ * (1-cutoff ‖u‖)

theorem travel_smooth : ContDiff ℝ ∞ (travel (E:=E)) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases h : u = 0
  · subst u
    have he : travel =ᶠ[𝓝 (0:E)] (fun _ => (0:ℝ)) := by
      have h₀ : ‖(0:E)‖ < 1/16 := by norm_num
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h₀)] with v hv
      rw [travel,cutoff_one (by rw [abs_norm];exact le_of_lt hv),sub_self,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
  have he : ContDiffAt ℝ ∞ (fun v : E => ‖v‖) u := contDiffAt_norm ℝ h
  exact he.mul (contDiffAt_const.sub (cutoff.contDiff.contDiffAt.comp u he))

omit [InnerProductSpace ℝ E] in
theorem travel_far {u : E} (hu : 1/8 < ‖u‖) :
    travel =ᶠ[𝓝 u] (fun v => ‖v‖) := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hu)] with v hv
  rw [travel,cutoff_zero (by rw [abs_norm];exact le_of_lt hv),sub_zero,mul_one]

theorem travel_df {u : E} (hu : 1/8 < ‖u‖) (x : E) :
    ‖u‖ * fderiv ℝ travel u x = inner ℝ u x := by
  have h := (travel_smooth.differentiable (by simp) u).hasFDerivAt
  have he : (fun v => ‖v‖^2) =ᶠ[𝓝 u] (fun v => travel v * travel v) := by
    filter_upwards [travel_far hu] with v hv
    rw [hv,pow_two]
  have hh := ((h.mul h).congr_of_eventuallyEq he).fderiv
  rw [fderiv_norm_sq_apply,(travel_far hu).eq_of_nhds] at hh
  have h₁ := DFunLike.congr_fun hh x
  simp only [add_apply,smul_apply,smul_eq_mul,
    innerSL_apply_apply,two_smul] at h₁
  linarith

def phase (x z ξ y : E) := inner ℝ (x-y) ξ + travel (y-z)

theorem phase_smooth (x z ξ : E) : ContDiff ℝ ∞ (phase x z ξ) :=
  ((contDiff_const.sub contDiff_id).inner ℝ contDiff_const).add
    (travel_smooth.comp (contDiff_id.sub contDiff_const))

theorem phase_df (x z ξ y : E) :
    fderiv ℝ (phase x z ξ) y x = -inner ℝ x ξ + fderiv ℝ travel (y-z) x := by
  have ha := ((hasFDerivAt_const (𝕜:=ℝ) x y).sub (hasFDerivAt_id y))
  have hb := ((hasFDerivAt_id y).sub (hasFDerivAt_const (𝕜:=ℝ) z y))
  have hc := (travel_smooth.differentiable (by simp) (y-z)).hasFDerivAt.comp y hb
  have hd := ha.inner ℝ (hasFDerivAt_const (𝕜:=ℝ) ξ y)
  rw [show fderiv ℝ (phase x z ξ) y = _ from (hd.add hc).fderiv]
  simp

#print axioms travel_smooth
#print axioms travel_far
#print axioms travel_df
#print axioms phase_smooth
#print axioms phase_df
end Emission
end Helmholtz.Instability.P1Flow

