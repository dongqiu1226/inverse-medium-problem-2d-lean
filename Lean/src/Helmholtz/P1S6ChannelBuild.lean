import Helmholtz.P1S6AxisProfile

/-! Lemma 6.2, lines 2221–2237, 2391–2401. Class C. All the strip conditions follow from a wider exact chart, the stated energy gap and a quantitative C¹ bound. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))


open Filter Topology Real
variable {e d : E} {a b w W l c : ℝ}

omit [FiniteDimensional ℝ E] in
theorem chart_flat (hc : M.Chart e d a b w l) (he : ‖e‖ = 1)
    {z : E} (hz : InStrip e d z a b w) : fderiv ℝ M.r z e = 0 := by
  have h₁ := hc.basis e
  rw [real_inner_self_eq_norm_sq,he] at h₁
  have hperp : inner ℝ d e = 0 := by nlinarith [sq_nonneg (inner ℝ d e)]
  let Z := fun t : ℝ => z + t • e
  have h₀ : Z 0 = z := by simp [Z]
  have hd : HasDerivAt Z e 0 := by
    simpa only [Z,one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), InStrip e d (Z t) a b w := by
    have h₁ : Continuous (fun t => inner ℝ e (Z t)) := by unfold Z;fun_prop
    have h₂ : Continuous (fun t => |inner ℝ d (Z t)|) := by unfold Z;fun_prop
    exact inter_mem (h₁.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [h₀];exact hz.1)))
      (h₂.continuousAt.preimage_mem_nhds (gt_mem_nhds (by rw [h₀];exact hz.2)))
  have hloc : (M.r ∘ Z) =ᶠ[𝓝 0] fun _ => M.r z := by
    filter_upwards [hn] with t ht
    apply add_left_cancel (a:=(1:ℝ))
    rw [Function.comp_apply,hc.profile _ ht,hc.profile _ hz]
    unfold Z
    rw [inner_add_right,real_inner_smul_right,hperp,mul_zero,add_zero]
  have hL := (M.sr.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [h₀] at hL
  exact hL.unique ((hasDerivAt_const (0:ℝ) (M.r z)).congr_of_eventuallyEq hloc)

omit [FiniteDimensional ℝ E] in
theorem channel_of_chart (hc : M.Chart e d a b W l) (he : ‖e‖ = 1)
    (hw : w < W) (hsmall : ∀ z, ‖fderiv ℝ M.r z‖ ≤ 1/100)
    (hcut : 1/2 ≤ c) (hgap : 1/cosh (l*w)^2 < c^2)
    (hs : ∀ z ∈ tsupport M.χ, InStrip e d z a b w) :
    M.Channel e d a b w c := by
  refine ⟨he,hcut,?_,?_,?_,hs⟩
  · intro z
    have hh := (fderiv ℝ M.r z).le_opNorm e
    rw [Real.norm_eq_abs,he,mul_one] at hh
    exact hh.trans (hsmall z)
  · intro z hz
    exact M.chart_flat hc he ⟨hz.1,hz.2.trans hw⟩
  intro z hz hy
  rw [hc.profile z ⟨hz,hy.trans_lt hw⟩]
  rw [← hy] at hgap
  rcases le_total 0 (inner ℝ d z) with hp|hp
  · rwa [abs_of_nonneg hp] at hgap
  rwa [abs_of_nonpos hp,mul_neg,cosh_neg] at hgap


#print axioms chart_flat
#print axioms channel_of_chart
end Model
end Helmholtz.Instability.P1Flow

