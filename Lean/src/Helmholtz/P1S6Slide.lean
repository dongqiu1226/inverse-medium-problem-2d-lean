import Helmholtz.P1S6RowPDE

/-! Section 6. Transport the horizontal test window along the whole strip segment. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def slide (ξ : ℝ) (ψ f : ℝ → ℂ) (t : ℝ) :=
  slice ξ ψ (fun x => f (x+t))

variable {ψ f : ℝ → ℂ}

theorem Test.slide_patch (hf : Test f) (ξ : ℝ) (hψ : Test ψ) :
    Patch (fun z => kernel ξ ψ z.2 * f (z.2+z.1)) := by
  have hk := kernel_test ξ hψ
  refine ⟨(hk.smooth.comp contDiff_snd).mul (hf.smooth.comp
    (contDiff_snd.add contDiff_fst)),?_⟩
  have hc : IsCompact (tsupport (kernel ξ ψ)) := hk.compact
  have hd : IsCompact (tsupport f) := hf.compact
  apply HasCompactSupport.of_support_subset_isCompact
    ((hd.prod hc).image ((continuous_fst.sub continuous_snd).prodMk continuous_snd))
  intro z hz
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (show kernel ξ ψ z.2 * f (z.2+z.1) ≠ 0 from hz)
  exact ⟨(z.2+z.1,z.2),⟨subset_tsupport _ hy,subset_tsupport _ hx⟩,by simp⟩

theorem Test.slide_test (hf : Test f) (ξ : ℝ) (hψ : Test ψ) : Test (slide ξ ψ f) :=
  (hf.slide_patch ξ hψ).marginal_test

theorem Test.slide_deriv (hf : Test f) (ξ : ℝ) (hψ : Test ψ) :
    deriv (slide ξ ψ f) = slide ξ ψ (deriv f) := by
  have ht := hf.slide_patch ξ hψ
  refine ht.marginal_deriv.trans ?_
  funext t
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  have h := congrFun (ht.derivX x) t
  exact h.symm.trans ((shift_deriv hf.smooth x t).const_mul (kernel ξ ψ x)).deriv

theorem Test.slide_forced (hf : Test f) (l ξ : ℝ) (hψ : Test ψ) :
    forced l (slide ξ ψ f) = slide ξ ψ (forced l f) := by
  funext t
  rw [forced,hf.slide_deriv ξ hψ,hf.d.slide_deriv ξ hψ]
  unfold slide forced
  have hc : Continuous (fun x => x+t) := continuous_id.add continuous_const
  rw [slice_add ξ hψ (f:=fun x => deriv (deriv f) (x+t))
    (g:=fun x => (l:ℂ)^2*f (x+t))
    (hf.d.d.smooth.continuous.comp hc)
    (continuous_const.mul (hf.smooth.continuous.comp hc)),slice_scale]

theorem Test.slide_forward (hf : Test f) (l ξ : ℝ) (hψ : Test ψ) (t : ℝ) :
    forward l (slide ξ ψ f) t = Complex.I * ((ξ+l:ℝ):ℂ) * slide ξ ψ f t -
      slide ξ (deriv ψ) f t := by
  have hs : ContDiff ℝ ∞ (fun x => f (x+t)) := hf.smooth.comp (contDiff_id.add contDiff_const)
  have he := slice_deriv ξ hψ hs
  have hd : deriv (fun x => f (x+t)) = fun x => deriv f (x+t) := by
    funext x
    have hh : HasDerivAt (fun z => f (z+t)) (deriv f (x+t)) x := by
      simpa only [one_smul,Function.comp_def] using!
        ((hf.smooth.differentiable (by simp) (x+t)).hasDerivAt.scomp x
          ((hasDerivAt_id' x).add_const t))
    exact hh.deriv
  rw [hd] at he
  rw [forward,hf.slide_deriv ξ hψ]
  unfold slide
  rw [he]
  push_cast
  ring

#print axioms Test.slide_patch
#print axioms Test.slide_test
#print axioms Test.slide_deriv
#print axioms Test.slide_forced
#print axioms Test.slide_forward
end Helmholtz.Instability.P1Strip
