import Helmholtz.Data

/-! Lemma 4.4, C. A globally smooth reciprocal for the squared
phase gradient, and a pointwise integration-by-parts identity for
a quadratic phase on the actual Euclidean momentum plane. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data
open scoped ContDiff
namespace Helmholtz.P1S4Phase

def recip (a u : ℝ) := Real.smoothTransition (2*u/a - 1) / u

theorem recip_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (recip a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (half_pos ha)] with u hu
    have hz : 2*u/a - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by
      linarith [show u < a/2 from hu]))
    simp [recip,Real.smoothTransition.zero_of_nonpos hz]
  · exact (Real.smoothTransition.contDiffAt.comp x
      (show ContDiffAt ℝ ∞ (fun u : ℝ => 2*u/a - 1) x by fun_prop)).div contDiffAt_id hx

theorem recip_exact {a u : ℝ} (ha : 0 < a) (hu : a ≤ u) :
    recip a u * u = 1 := by
  have h : 1 ≤ 2*u/a - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ ha]
    linarith
  rw [recip,Real.smoothTransition.one_of_one_le h,div_mul_cancel₀ _ (ha.trans_le hu).ne']

def velocity (B : Plane) (A : ℝ) (ξ : Plane) := B - (2*A) • ξ

def exponential (B : Plane) (A L : ℝ) (ξ : Plane) : ℂ :=
  Complex.exp (↑(L * (inner ℝ B ξ - ‖ξ‖^2*A)) * Complex.I)

def basis := EuclideanSpace.basisFun (Fin 2) ℝ

def coefficient (a : ℝ) (v : Plane) (i : Fin 2) : ℂ :=
  -Complex.I * ↑(recip a (‖v‖^2) * inner ℝ v (basis i))

theorem exponential_smooth (B : Plane) (A L : ℝ) :
    ContDiff ℝ ∞ (exponential B A L) := by
  have h : ContDiff ℝ ∞ (fun ξ : Plane => L * (inner ℝ B ξ - ‖ξ‖^2*A)) :=
    contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).sub
      ((contDiff_id.norm_sq ℝ).mul contDiff_const))
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

theorem exponential_norm (B : Plane) (A L : ℝ) (ξ : Plane) :
    ‖exponential B A L ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem derivative (B : Plane) (A L : ℝ) (ξ e : Plane) :
    fderiv ℝ (exponential B A L) ξ e =
      exponential B A L ξ * Complex.I * ↑L * ↑(inner ℝ (velocity B A ξ) e) := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) ξ
  have hd := (((innerSL ℝ B).hasFDerivAt (x := ξ)).sub
    (hid.norm_sq.mul_const A)).const_mul L
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp ξ hd).mul_const Complex.I).cexp
  have hg := congrArg (fun T : Plane →L[ℝ] ℂ => T e) he.fderiv
  change fderiv ℝ (exponential B A L) ξ e = _ at hg
  rw [hg]
  simp only [exponential,velocity,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    sub_apply,add_apply,ContinuousLinearMap.id_apply,innerSL_apply_apply,
    inner_sub_left,real_inner_smul_left,two_smul,id_eq,Complex.ofRealCLM_apply,
    Function.comp_apply,Pi.sub_apply]
  push_cast
  ring

theorem phase_identity {a : ℝ} (ha : 0 < a) (B : Plane) (A L : ℝ) (ξ : Plane)
    (hv : a ≤ ‖velocity B A ξ‖^2) :
    (∑ i : Fin 2, coefficient a (velocity B A ξ) i *
      fderiv ℝ (exponential B A L) ξ (basis i)) =
        ↑L * exponential B A L ξ := by
  let v := velocity B A ξ
  have h (i : Fin 2) : coefficient a v i * fderiv ℝ (exponential B A L) ξ (basis i) =
      (↑L * exponential B A L ξ) * ↑(recip a (‖v‖^2) * (inner ℝ v (basis i))^2) := by
    rw [derivative,coefficient]
    change -Complex.I * ↑(recip a (‖v‖^2) * inner ℝ v (basis i)) *
      (exponential B A L ξ * Complex.I * ↑L * ↑(inner ℝ v (basis i))) = _
    push_cast
    linear_combination - (↑L * exponential B A L ξ * ↑(recip a (‖v‖^2)) *
      ↑(inner ℝ v (basis i))^2) * Complex.I_sq
  change (∑ i : Fin 2, coefficient a v i * _) = _
  simp_rw [h]
  rw [← Finset.mul_sum,← Complex.ofReal_sum,← Finset.mul_sum,
    basis.sum_sq_inner_left,recip_exact ha (show a ≤ ‖v‖^2 from hv),Complex.ofReal_one,mul_one]

#print axioms recip_smooth
#print axioms recip_exact
#print axioms exponential_smooth
#print axioms exponential_norm
#print axioms derivative
#print axioms phase_identity
end Helmholtz.P1S4Phase
end
