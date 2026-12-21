import ScFilterMoments

/-!
Lemma 4.7, lines 1143 and 1172. The very same even
convolution used for the quadratic Taylor error has the
prescribed Fourier support. This is an exact identity.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {β b q : Plane → ℝ} {D h ε : ℝ}

def filterSpectrum (β : Plane → ℝ) (h : ℝ) (v : Signal) (ξ : Plane) :=
  (β (scaled h ξ):ℂ) * physicalFrame v ξ

theorem filter_compact (hb : flatCut β ε) (hh : 0 < h) :
    HasCompactSupport (fun ξ ↦ (β (scaled h ξ):ℂ)) := by
  refine scaled_compact (m := fun ξ ↦ (β ξ:ℂ)) ?_ hh
  refine (show IsCompact (tsupport β) from
    plateau_compact (a := ε) (b := 2*ε) hb).of_isClosed_subset isClosed_closure ?_
  apply closure_mono
  intro ξ hξ
  change (β ξ:ℂ) ≠ 0 at hξ
  exact fun hh' ↦ hξ (by rw [hh',Complex.ofReal_zero])

theorem spectrum_l1 (hb : flatCut β ε) (hh : 0 < h) (v : Signal) :
    Integrable (filterSpectrum β h v) := by
  have hc : Continuous (fun ξ ↦ (β (scaled h ξ):ℂ)) :=
    Complex.continuous_ofReal.comp (hb.1.continuous.comp ((continuous_const (y := 2*Real.pi*h)).smul (continuous_id (X := Plane))))
  exact compact_product hc (filter_compact hb hh) (physicalFrame v)

theorem spectrum_supported (hb : flatCut β ε) (v : Signal) (h : ℝ) :
    ∀ ξ, 2*ε ≤ ‖scaled h ξ‖ → filterSpectrum β h v ξ = 0 := by
  intro ξ hx
  simp [filterSpectrum,hb.2.2.2.2 _ hx]

theorem plus_integrable (hb : EvenResponse β b) (hc : Continuous q)
    (hq : ∀ x, |q x| ≤ D) (h : ℝ) (x : Plane) :
    Integrable (fun z : Plane ↦ b z*q (x+h • z)) := by
  have ht : Continuous (fun z : Plane ↦ q (x+h • z)) := by fun_prop
  apply (hb.finite.norm.mul_const D).mono'
    (hb.finite.aestronglyMeasurable.mul ht.aestronglyMeasurable)
  filter_upwards with z
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)

theorem plus_exact (hb : EvenResponse β b) (hc : Continuous q)
    (hq : ∀ x, |q x| ≤ D) (h : ℝ) (x : Plane) :
    exactLow b q h x = ∫ z, b z*q (x+h • z) := by
  have hi := plus_integrable hb hc hq h x
  have hi' := plus_integrable hb hc hq (-h) x
  have ht : (∫ z, b z*q (x+(-h) • z)) = ∫ z, b z*q (x+h • z) := by
    rw [← integral_neg_eq_self (fun z ↦ b z*q (x+h • z))]
    simp only [hb.parity,smul_neg,neg_smul]
  have he (z : Plane) : b z * central q x (h • z) =
      (b z*q (x+h • z) + b z*q (x+(-h) • z))/2 := by
    rw [neg_smul,← sub_eq_add_neg,central]
    ring
  unfold exactLow
  simp_rw [he]
  rw [integral_div,integral_add hi hi',ht]
  ring


theorem filter_exact (inv : InverseL1 physicalFrame) (dil : PlaneDilation)
    (hβ : flatCut β ε) (hb : EvenResponse β b) (hh : 0 < h) (hc : Continuous q)
    (hq : ∀ x, |q x| ≤ D) {v : Signal} (hv : ∀ᵐ x : Plane, v x = (q x:ℂ))
    (x : Plane) :
    (exactLow b q h x:ℂ) = inverseIntegral (filterSpectrum β h v) x := by
  have hm : Continuous (fun ξ ↦ (β (scaled h ξ):ℂ)) :=
    Complex.continuous_ofReal.comp (hβ.1.continuous.comp ((continuous_const (y := 2*Real.pi*h)).smul (continuous_id (X := Plane))))
  let A := planeProfile (fun ξ ↦ (β ξ:ℂ))
  let F := fun y ↦ convolutionKernel A h x y * (q y:ℂ)
  have hF : inverseIntegral (filterSpectrum β h v) x = ∫ y, F y := by
    exact (inverse_row_pair inv hm (filter_compact hβ hh) v x).2.trans (by
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      simp only [F,A,hy,inverse_scale dil (fun ξ ↦ (β ξ:ℂ)) hh])
  have he (z : Plane) : F (h • z+x) = ((h^2:ℝ):ℂ)⁻¹ * ((b z*q (x+h • z):ℝ):ℂ) := by
    unfold F convolutionKernel
    rw [show x-(h • z+x) = -(h • z) by abel,smul_neg,inv_smul_smul₀ hh.ne',
      show A (-z) = (b z:ℂ) from (hb.inverse (-z)).symm.trans
        (congrArg (fun t : ℝ ↦ (t:ℂ)) (hb.parity z)),
      add_comm (h • z),Complex.ofReal_mul,mul_assoc]
  have ht := dil h hh (fun z ↦ F (z+x))
  simp_rw [he] at ht
  rw [integral_const_mul,integral_add_right_eq_self] at ht
  have hn : ((h^2:ℝ):ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [hF,plus_exact hb hc hq,← integral_complex_ofReal]
  exact mul_left_cancel₀ hn ht

#print axioms filter_compact
#print axioms spectrum_l1
#print axioms spectrum_supported
#print axioms plus_integrable
#print axioms plus_exact
#print axioms filter_exact

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
