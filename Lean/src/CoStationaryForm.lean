import GeStationaryKernel
import CoRadialSchur
import SchurIntegral

/-! Paper 1851–1860, 1891–1912. Kernels are controlled only at distinct
points. The arbitrary choice of a measurable diagonal representative
therefore plays no role. L² functions are genuine real Lp classes. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate
namespace Helmholtz.Paper.Stationary
open Helmholtz.Concentration
open Helmholtz.Concentration.LocalResolvent (rowCap absForm absolute_estimate)
open Helmholtz.Paper.Schur

abbrev interior (R : ℝ) := (volume : Measure Plane).restrict (ball (0:Plane) R)
def gapRadius (q : PairX) := ‖q.1-q.2‖
def riesz (R : ℝ) (g : Scalar) :=
  ∫ q : PairX, |g q.1*g q.2|/gapRadius q ∂(interior R).prod (interior R)

def dominated (R : ℝ) (E F : PairX → ℝ) :=
  ∀ q : PairX, q.1 ∈ ball (0:Plane) R → q.2 ∈ ball (0:Plane) R →
    q.1 ≠ q.2 → |E q| ≤ F q

def finiteForm (R : ℝ) (E : PairX → ℝ) (g v : Scalar) :=
  Integrable (formIntegrand E g v) ((interior R).prod (interior R))

abbrev TestL2 := Lp ℝ 2 (volume : Measure Plane)

theorem gap_nonneg (q : PairX) : 0 ≤ gapRadius q := norm_nonneg _
theorem gap_measurable : Measurable gapRadius := by unfold gapRadius; fun_prop

theorem disk_ae (R : ℝ) : ∀ᵐ x ∂interior R, x ∈ ball (0:Plane) R :=
  ae_restrict_mem measurableSet_ball

theorem distinct_ae (R : ℝ) :
    ∀ᵐ q : PairX ∂(interior R).prod (interior R),
      q.1 ∈ ball (0:Plane) R ∧ q.2 ∈ ball (0:Plane) R ∧ q.1 ≠ q.2 := by
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · filter_upwards [disk_ae R] with x hx
    have hn : ∀ᵐ y ∂interior R, y ≠ x :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [disk_ae R,hn] with y hy h
    exact ⟨hx,hy,Ne.symm h⟩
  · exact (measurable_fst measurableSet_ball).inter
      ((measurable_snd measurableSet_ball).inter
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet)

theorem lp_square (v : TestL2) :
    Integrable (fun x ↦ v x ^ 2) ∧ (∫ x, v x ^ 2) = ‖v‖^2 := by
  refine ⟨(memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable v)).mp (Lp.memLp v),?_⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem dominated.ae {R : ℝ} {E F : PairX → ℝ} (he : dominated R E F) :
    ∀ᵐ q ∂(interior R).prod (interior R), |E q| ≤ F q := by
  filter_upwards [distinct_ae R] with q h
  exact he q h.1 h.2.1 h.2.2

theorem form_major {R : ℝ} {E W : PairX → ℝ} {g v : Scalar}
    (hm : Measurable E) (hg : Measurable g) (hv : Measurable v)
    (hi : Integrable W ((interior R).prod (interior R)))
    (he : ∀ᵐ q ∂(interior R).prod (interior R), |g q.1*v q.2| * |E q| ≤ W q) :
    finiteForm R E g v ∧ |pairing (interior R) E g v| ≤
      ∫ q, W q ∂(interior R).prod (interior R) := by
  have hf : Measurable (formIntegrand E g v) :=
    ((hg.comp measurable_fst).mul (hv.comp measurable_snd)).mul hm
  have hb : ∀ᵐ q ∂(interior R).prod (interior R), ‖formIntegrand E g v q‖ ≤ W q := by
    filter_upwards [he] with q h
    rwa [formIntegrand,Real.norm_eq_abs,abs_mul]
  have h := hi.mono' hf.aestronglyMeasurable hb
  refine ⟨h,?_⟩
  rw [pairing,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae h.norm hi hb)

#print axioms gap_nonneg
#print axioms gap_measurable
#print axioms disk_ae
#print axioms distinct_ae
#print axioms lp_square
#print axioms dominated.ae
#print axioms form_major
end Helmholtz.Paper.Stationary
end
