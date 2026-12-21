import Helmholtz.P1S4Angle

/-! Lemma 4.4, C. The angular integrand is smooth even at a zero of
the complex denominator. On an entire neighborhood of such a point
the product is zero, by the annulus and angle conditions. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.ShortSymbol
open Helmholtz.P1S4Regular
open scoped ContDiff
namespace Helmholtz.P1S4Circle

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X}
    {m n t : X → ℝ} {x ζ : X → Plane}

theorem denominator (hm : ContDiffAt ℝ ∞ m u) (hn : ContDiffAt ℝ ∞ n u)
    (ht : ContDiffAt ℝ ∞ t u) (hp : 0 < m u) (hq : 0 < n u) :
    ContDiffAt ℝ ∞ (fun y => circleMap 1 (Real.sqrt (n y / m y)) (t y)) u := by
  have hr := (hn.div hm hp.ne').sqrt (div_pos hq hp).ne'
  have hr' := Complex.ofRealCLM.contDiff.contDiffAt.comp u hr
  have ht' := Complex.ofRealCLM.contDiff.contDiffAt.comp u ht
  exact contDiffAt_const.add (hr'.mul ((ht'.mul contDiffAt_const).cexp))

theorem vector {D : X → ℂ} (hζ : ContDiffAt ℝ ∞ ζ u) (hD : ContDiffAt ℝ ∞ D u)
    (hu : D u ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => coord.symm (coord (ζ y) / D y)) u := by
  simp only [div_eq_mul_inv]
  have hc := coord.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp u hζ
  exact coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp u
    (hc.mul (hD.inv hu))

variable {b d : Symbol} {χ : ℝ → ℝ} {l R c A : ℝ}

theorem amplitude_smooth (w : Window b d χ l R c A) (hR : 0 < R)
    (hb : ContDiff ℝ ∞ (Function.uncurry b)) (hd : ContDiff ℝ ∞ (Function.uncurry d))
    (hχ : ContDiff ℝ ∞ χ)
    (hm : ContDiffAt ℝ ∞ m u) (hn : ContDiffAt ℝ ∞ n u) (ht : ContDiffAt ℝ ∞ t u)
    (hx : ContDiffAt ℝ ∞ x u) (hζ : ContDiffAt ℝ ∞ ζ u)
    (hp : 0 < m u) (hq : 0 < n u) :
    ContDiffAt ℝ ∞ (fun y => amplitude b d χ (m y) (n y) (x y) (ζ y) (t y)) u := by
  let D := fun y => circleMap 1 (Real.sqrt (n y / m y)) (t y)
  have hD : ContDiffAt ℝ ∞ D u := denominator hm hn ht hp hq
  by_cases hu : D u = 0
  · have ha := div_pos (mul_pos w.lower w.angle) hR
    have he : ‖D u‖ < l*c/R := by simpa [hu] using ha
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 u, ‖D y‖ < l*c/R := hD.continuousAt.norm.preimage_mem_nhds (Iio_mem_nhds he)
    filter_upwards [hev] with y hy
    by_contra h
    exact hy.not_ge (active_angle w hR h).2
  · have hξ := vector hζ hD hu
    have hη := hζ.sub hξ
    have hb' := hb.contDiffAt.comp u (hx.prodMk hξ)
    have hd' := hd.contDiffAt.comp u (hx.prodMk hη)
    have h₁ := hχ.contDiffAt.comp u ((hξ.norm_sq ℝ).div hm hp.ne')
    have h₂ := hχ.contDiffAt.comp u ((hη.norm_sq ℝ).div hn hq.ne')
    have hw : ContDiffAt ℝ ∞ (fun y => weight (m y) (n y) (t y)) u :=
      hn.div (contDiffAt_const.mul (hD.norm_sq ℝ)) (by
        change 2 * ‖D u‖^2 ≠ 0
        exact mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)))
    exact (((hb'.mul hd').mul h₁).mul h₂).mul hw

#print axioms denominator
#print axioms vector
#print axioms amplitude_smooth
end Helmholtz.P1S4Circle
end
