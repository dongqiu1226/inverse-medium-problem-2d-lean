import InxAcoustic
import NicholsonLower
import DiskNicholson

/-!
Lemma 2.3, lines 530–546. The angular measure is unnormalized arc length on Ioc 0 (2π). Work with raw integrals so that the same 2π cancels on the near and far sides.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


abbrev Field := Plane → ℂ
abbrev Slice := ℝ → ℂ

def raw (f : Slice) (j : ℤ) : ℂ := ∫ θ, f θ * conj (phase j θ) ∂ν
def sectionAt (v : Field) (r : ℝ) : Slice := fun θ ↦ v (r • axis θ)
def sectionMass (f : Slice) := ∫ θ, ‖f θ‖^2 ∂ν

def CircleParseval : Prop :=
  ∀ f : Slice, Continuous f →
    HasSum (fun j : ℤ ↦ ‖raw f j‖^2) ((2*π)*sectionMass f)

theorem finite_arc : IsFiniteMeasure ν := by
  refine ⟨?_⟩
  rw [ν,Measure.restrict_apply_univ,Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

theorem compact_arc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hc : Continuous f) : Integrable f ν :=
  (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (0:ℝ)) (b := 2*π))).mono_set
    Ioc_subset_Icc_self

theorem arc_mass : (∫ _θ, (1:ℝ) ∂ν) = 2*π := by
  rw [ν,← intervalIntegral.integral_of_le (by positivity)]
  simp [intervalIntegral.integral_const]

theorem arc_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {B : ℝ} (hf : ∀ θ ∈ Icc (0:ℝ) (2*π), ‖f θ‖ ≤ B) :
    ‖∫ θ, f θ ∂ν‖ ≤ (2*π)*B := by
  have hu : (∫ _θ, B ∂ν) = (2*π)*B := by
    rw [ν,← intervalIntegral.integral_of_le (by positivity)]
    simp [intervalIntegral.integral_const]
  rw [← hu]
  apply norm_integral_le_of_norm_le (compact_arc continuous_const)
  unfold ν
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact hf θ (Ioc_subset_Icc_self hθ)

theorem raw_integrable {f : Slice} (hc : Continuous f) (j : ℤ) :
    Integrable (fun θ ↦ f θ * conj (phase j θ)) ν :=
  compact_arc (hc.mul (phase_cont j).star)

theorem raw_sub {f g : Slice} (hf : Continuous f) (hg : Continuous g) (j : ℤ) :
    raw (f-g) j = raw f j-raw g j := by
  rw [raw,raw,raw,← integral_sub (raw_integrable hf j) (raw_integrable hg j)]
  simp only [Pi.sub_apply,sub_mul]

theorem raw_scale (f : Slice) (a : ℂ) (j : ℤ) :
    raw (fun θ ↦ a*f θ) j = a*raw f j := by
  simp only [raw,mul_assoc,integral_const_mul]

theorem raw_norm (f : Slice) (j : ℤ) (θ : ℝ) :
    ‖f θ * conj (phase j θ)‖ = ‖f θ‖ := by
  rw [norm_mul,Complex.norm_conj,phase_norm,mul_one]

theorem raw_le {f : Slice} {B : ℝ} (hb : ∀ θ ∈ Icc (0:ℝ) (2*π), ‖f θ‖ ≤ B)
    (j : ℤ) : ‖raw f j‖ ≤ (2*π)*B :=
  arc_bound fun θ hθ ↦ (raw_norm f j θ).trans_le (hb θ hθ)

theorem circle_bound (hP : CircleParseval) {f g : Slice} (hf : Continuous f)
    (hg : Continuous g) {C : ℝ} (h : ∀ j : ℤ, ‖raw f j‖^2 ≤ C * ‖raw g j‖^2) :
    sectionMass f ≤ C*sectionMass g := by
  have hi := hasSum_le h (hP f hf) ((hP g hg).mul_left C)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  linarith only [hi]

#print axioms finite_arc
#print axioms compact_arc
#print axioms arc_mass
#print axioms arc_bound
#print axioms raw_integrable
#print axioms raw_sub
#print axioms raw_scale
#print axioms raw_norm
#print axioms raw_le
#print axioms circle_bound

end Helmholtz.Direct.Comparison
end
