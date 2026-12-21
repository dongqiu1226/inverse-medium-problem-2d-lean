import Helmholtz.LogPotential

/- Appendix B.1. The sign in the imaginary part can change only where the
density vanishes on a neighbourhood. In particular no smoothing of the
sign function and no extra regularity of the problem data is required. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines
open scoped ContDiff

theorem polynomial_smooth (a b d : ℝ) : ContDiff ℝ ∞ (Poles.poly a b d) := by
  have h (j : ℝ) : ContDiff ℝ ∞ (fun z : Plane => z 1+j*z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff)
  exact (((((h a).mul (h b)).mul (h d)).sub (h a)).sub (h b)).sub (h d)

theorem slope_continuous (a b d : ℝ) : Continuous (Poles.slope a b d) := by
  unfold Poles.slope cubicSlope
  fun_prop

theorem boundary_smooth (l : ℕ) (a b d : ℝ) :
    ContDiff ℝ ∞ (Poles.boundary l a b d) := by
  let H (k : ℝ) (s : Plane) : ℂ := (Poles.principal l (Poles.poly a b d s) : ℂ) +
    ((k * jet l (Poles.poly a b d s) : ℝ) : ℂ)*I
  have hp := polynomial_smooth a b d
  have hi (k : ℝ) : ContDiff ℝ ∞ (H k) :=
    (Complex.ofRealCLM.contDiff.comp ((smooth_principal l).comp hp)).add
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((smooth_jet l).comp hp))).mul contDiff_const)
  have he (s : Plane) :
      Poles.boundary l a b d s =
        H (if Poles.slope a b d s < 0 then Real.pi else -Real.pi) s := by
    apply Complex.ext <;> simp [Poles.boundary,H,jet,mul_re,mul_im]
  rw [contDiff_iff_contDiffAt]
  intro s
  have h := (slope_continuous a b d).tendsto s
  rcases lt_trichotomy (Poles.slope a b d s) 0 with hn | hz | hpos
  · apply (hi Real.pi).contDiffAt.congr_of_eventuallyEq
    filter_upwards [h.eventually (Iio_mem_nhds hn)] with z hz'
    rw [he,if_pos (show Poles.slope a b d z < 0 from hz')]
  · have hgap : 1 < |Poles.poly a b d s| := by
      by_contra! hsmall
      have hbound : 1 ≤ |Poles.slope a b d s| := (derivative_gap hsmall).1
      rw [hz,abs_zero] at hbound
      norm_num at hbound
    apply (hi 0).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(hp.continuous.abs.tendsto s).eventually (Ioi_mem_nhds hgap)] with z hz'
    have hj : jet l (Poles.poly a b d z) = 0 := Poles.jets_zero bump_support l
      (fun ht => not_le.mpr (show 1 < |Poles.poly a b d z| from hz')
        (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))
    rw [he]
    simp [H,hj]
  · apply (hi (-Real.pi)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [h.eventually (Ioi_mem_nhds hpos)] with z hz'
    rw [he,if_neg (not_lt.mpr (show 0 < Poles.slope a b d z from hz').le)]

theorem candidate_smooth (c : ℝ) (l : ℕ) :
    ContDiff ℝ ∞ (Poles.candidate c l) :=
  (boundary_smooth l (-c/2) 0 (c/2)).mul (boundary_smooth l (c/4) (c/3) (3*c/4))

theorem candidate_after_smooth {c K : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹)
    (hh : Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume)
    (hq : ContDiff ℝ r (reconstructed (imagPart (Poles.candidate c (2*D)))))
    (hK : 0 ≤ K)
    (hdec : ∀ x y : ℝ, |reconstructed (imagPart (Poles.candidate c (2*D))) !₂[x,y]| *
      (1 + |y|)^2 ≤ K) :
    AreaWitness c r D (reconstructed (imagPart (Poles.candidate c (2*D))))
      (Poles.candidate c (2*D)) := by
  exact candidate_after_trace hc hr hD ((candidate_smooth c (2*D)).of_le
    (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)) hg hh hq hK hdec

#print axioms polynomial_smooth
#print axioms slope_continuous
#print axioms boundary_smooth
#print axioms candidate_smooth
#print axioms candidate_after_smooth
end Helmholtz.Concentration.Lines
end
