import HourBDefect
import GeWKBCollar
import HourDWeak

/-! Local patching in Lemma 5.2. Test the regular part against
compactly supported smooth functions and use the exact free point
source for the singular part. A value assigned to the field at its
pole cannot affect the resulting distribution. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.SmoothRows Helmholtz.Paper.WKB
open Helmholtz.Direct.Comparison (dx residual)
open Helmholtz.HourD (classical_forced laplace_dx)
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1600000

variable {k : ℝ} {n : Medium} {v w u F S : Wave} {J : Wave → ℂ} {x y : Plane}

theorem classical_negative (hv : ContDiff ℝ 2 v) (k : ℝ) :
    rawForced k 1 v (negativeHelmholtz 1 k v) := by
  apply classical_forced hv
  intro x
  have he (i : Fin 2) : dx i (dx i v) x = dirTwo v x i := by
    have hd : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
    have h := ((hd.differentiable one_ne_zero x).hasFDerivAt).clm_apply
      (hasFDerivAt_const (basisVec i) x)
    unfold dx dirTwo
    rw [h.fderiv]
    simp
  rw [Helmholtz.Direct.Comparison.residual,laplace_dx hv,he,he,negativeHelmholtz,complexLaplace_two]
  ring

theorem smooth_difference (he : w =ᶠ[𝓝 y] u)
    (hw : ∀ x, x ≠ y → LocalC w x) (hu : ∀ x, x ≠ y → LocalC u x) :
    ContDiff ℝ 2 (w-u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = y
  · subst x
    refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    rw [Pi.sub_apply,hz,sub_self]
  exact (hw x h).here.sub (hu x h).here

theorem test_regular_part (hk : 0 < k) (he : w =ᶠ[𝓝 y] u)
    (hw : ∀ x, x ≠ y → LocalC w x) (hu : ∀ x, x ≠ y → LocalC u x)
    (hf : equation (1/k) 1 u J) (hh : ∀ x, x ≠ y → negativeHelmholtz 1 k u x = 0)
    (h : ∀ x, x ≠ y → negativeHelmholtz n.n k w x = F x+S x) :
    approximate k n w F S J := by
  intro φ hφ ht
  obtain ⟨hi,hi'⟩ := hf φ hφ ht
  obtain ⟨hj,hj'⟩ := classical_negative (smooth_difference he hw hu) k φ hφ ht
  let a := fun x ↦ u x * testAction (1/k) 1 φ x
  let b := fun x ↦ (w-u) x*(-lap φ x-(k:ℂ)^2*((1:Plane → ℝ) x:ℂ)*φ x) -
    negativeHelmholtz 1 k (w-u) x*φ x
  let f := fun x ↦ w x * testAction (1/k) n.n φ x - ((1/k:ℝ):ℂ)^2*((F x+S x)*φ x)
  let z : ℂ := ((1/k:ℝ):ℂ)^2
  have hy : ∀ᵐ x : Plane, x ≠ y := by apply ae_iff.mpr; simp
  have hx : f =ᵐ[volume] fun x ↦ a x + z*b x := by
    filter_upwards [hy] with x hx
    have hr : negativeHelmholtz 1 k (w-u) x = negativeHelmholtz 1 k w x := by
      have ht' := negative_sub 1 k (hw x hx) (hu x hx)
      rw [hh x hx,sub_zero] at ht'
      exact ht'
    have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
    unfold f a z b
    rw [hr,← h x hx]
    simp only [negativeHelmholtz,Pi.sub_apply,testAction,Pi.one_apply,Complex.ofReal_one]
    push_cast
    field_simp
    <;> ring
  have hi₁ : Integrable a volume := hi
  have hj₁ : Integrable b volume := hj
  have hz := hi₁.add (hj₁.const_mul z)
  refine ⟨hz.congr hx.symm,?_⟩
  rw [integral_congr_ae hx,integral_add hi₁ (hj₁.const_mul z),integral_const_mul,
    show (∫ x, a x) = _ from hi',show (∫ x, b x) = 0 from hj',mul_zero,add_zero]

def coreTerm (n : Medium) (k : ℝ) (χ : ScalarField) (v : Wave) (y : Plane) : Wave :=
  fun x ↦ if x = y then 0 else (χ x:ℂ)*negativeHelmholtz n.n k v x

def outerTerm (χ : ScalarField) (v : Wave) : Wave :=
  fun x ↦ -((laplace χ x:ℂ)*v x+2*crossDerivative χ v x)

theorem patch_test (hk : 0 < k) {χ : ScalarField}
    (hχ : ContDiff ℝ 2 χ) (hχ' : χ =ᶠ[𝓝 y] fun _ ↦ 1)
    (he : v =ᶠ[𝓝 y] u) (hv : ∀ x, x ≠ y → LocalC v x)
    (hu : ∀ x, x ≠ y → LocalC u x)
    (hf : equation (1/k) 1 u J) (hh : ∀ x, x ≠ y → negativeHelmholtz 1 k u x = 0)
    (n : Medium) :
    approximate k n (cutWave χ v) (coreTerm n k χ v y) (outerTerm χ v) J := by
  have hc (x : Plane) : LocalC χ x := Eventually.of_forall (fun _ ↦ hχ.contDiffAt)
  have he' : cutWave χ v =ᶠ[𝓝 y] u := by
    filter_upwards [he,hχ'] with x hx hx'
    simp [cutWave,hx,hx']
  refine test_regular_part hk he' (fun x hx ↦ (hc x).cut (hv x hx)) hu hf hh ?_
  intro x hx
  rw [negative_cut n.n k (hc x) (hv x hx),coreTerm,if_neg hx,outerTerm,sub_eq_add_neg]

theorem outer_vanish {χ : ScalarField} {c : ℝ} (hχ : χ =ᶠ[𝓝 x] fun _ ↦ c) (v : Wave) :
    outerTerm χ v x = 0 := by
  have hh : fderiv ℝ χ =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hχ] with z hz
    have hz' : χ =ᶠ[𝓝 z] fun _ ↦ c := hz
    rw [hz'.fderiv_eq]; simp
  simp [outerTerm,laplace,crossDerivative,dirOne,hh.fderiv_eq,hh.eq_of_nhds]

#print axioms classical_negative
#print axioms test_regular_part
#print axioms patch_test
end Helmholtz.Simple.Upper.Defect
end
