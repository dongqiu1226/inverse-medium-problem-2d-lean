import CircularEntries

/-!
Lemma 5.1. Real overlap of a finite rectangle of Fourier modes with the
full measured field. This is the finite part of the two-angle Parseval
identity; neither a Hilbert–Schmidt bound nor completeness of an angular
basis is assumed.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift
open scoped ComplexConjugate

abbrev angularArea := angles.prod angles
abbrev squareClosed := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)

theorem square_compact : IsCompact squareClosed := isCompact_Icc.prod isCompact_Icc

theorem angular_mem {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ → E} (hc : Continuous F) :
    Integrable F angularArea := by
  have hi : IntegrableOn F squareClosed (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact square_compact
  unfold angularArea angles
  rw [Measure.prod_restrict]
  exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem character_conj (i : ℤ) (t : ℝ) : conj (character (-i) t) = character i t := by
  simp [character,wave,← Complex.exp_conj]

theorem project_square {F : Signal} (hc : Continuous (Function.uncurry F)) (i j : ℤ) :
    (∫ z, character i z.1 * character j z.2 * F z.1 z.2 ∂angularArea) =
      periodC * fourierEntry F (-i) j := by
  have h : Continuous (fun z : ℝ × ℝ =>
      character i z.1 * character j z.2 * F z.1 z.2) :=
    (((character_cont i).comp continuous_fst).mul
      ((character_cont j).comp continuous_snd)).mul hc
  rw [integral_prod _ (angular_mem h),fourierEntry,mul_inv_cancel_left₀ period_ne,neg_neg]
  apply integral_congr_ae
  filter_upwards with β
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with α
  exact mul_assoc _ _ _

def atom (F : Signal) (i j : ℤ) (z : ℝ × ℝ) :=
  (periodC⁻¹ * fourierEntry F (-i) j) * (character (-i) z.1 * character (-j) z.2)

def overlap (F : Signal) (P : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :=
  (conj (P z) * F z.1 z.2).re

def reconstruction (F : Signal) (I : Finset ℤ) (z : ℝ × ℝ) :=
  ∑ i ∈ I, ∑ j ∈ I, atom F i j z

theorem atom_cont (F : Signal) (i j : ℤ) : Continuous (atom F i j) :=
  continuous_const.mul (((character_cont (-i)).comp continuous_fst).mul
    ((character_cont (-j)).comp continuous_snd))

theorem overlap_cont {F : Signal} {P : ℝ × ℝ → ℂ}
    (hc : Continuous (Function.uncurry F)) (hp : Continuous P) :
    Continuous (overlap F P) :=
  Complex.continuous_re.comp ((continuous_star.comp hp).mul hc)

theorem atom_overlap {F : Signal} (hc : Continuous (Function.uncurry F)) (i j : ℤ) :
    (∫ z, overlap F (atom F i j) z ∂angularArea) = entrySq F i j := by
  let w := fourierEntry F (-i) j
  let G := fun z : ℝ × ℝ => conj (atom F i j z) * F z.1 z.2
  have hi : Integrable G angularArea :=
    angular_mem ((continuous_star.comp (atom_cont F i j)).mul hc)
  have hconj : conj periodC = periodC := by simp [periodC]
  have h : (∫ z, G z ∂angularArea) = conj w * w := by
    have he : G = fun z => (periodC⁻¹ * conj w) *
        (character i z.1 * character j z.2 * F z.1 z.2) := by
      funext z
      simp only [G,atom,map_mul,map_inv₀,hconj,character_conj,w]
      ring
    rw [he,integral_const_mul,project_square hc i j]
    change periodC⁻¹ * conj w * (periodC*w) = _
    have hp := period_ne
    field_simp
  change (∫ z, Complex.reCLM (G z) ∂angularArea) = ‖w‖^2
  rw [Complex.reCLM.integral_comp_comm hi,h,Complex.sq_norm,Complex.normSq_apply]
  change (conj w * w).re = _
  simp [Complex.mul_re]
  <;> ring

theorem finite_overlap {F : Signal} (hc : Continuous (Function.uncurry F)) (I : Finset ℤ) :
    (∫ z, overlap F (reconstruction F I) z ∂angularArea) = block I F := by
  have he (z : ℝ × ℝ) : overlap F (reconstruction F I) z =
      ∑ i ∈ I, ∑ j ∈ I, overlap F (atom F i j) z := by
    simp only [overlap,reconstruction,map_sum,Finset.sum_mul,Complex.re_sum]
  have hi (i j : ℤ) := angular_mem (overlap_cont hc (atom_cont F i j))
  have hinner (i : ℤ) : Integrable (fun z => ∑ j ∈ I, overlap F (atom F i j) z) angularArea :=
    integrable_finsetSum _ (fun j _ => hi i j)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hinner i)]
  unfold block
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl (fun j _ => atom_overlap hc i j)

#print axioms square_compact
#print axioms angular_mem
#print axioms character_conj
#print axioms project_square
#print axioms atom_cont
#print axioms overlap_cont
#print axioms atom_overlap
#print axioms finite_overlap
end Helmholtz.Simple.CircularData
end
