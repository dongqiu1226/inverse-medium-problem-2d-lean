import CnSourceAnnulus
import NicholsonZero

/-!
Lemma 3.2. The density in the input L²(dθ) and the operator integrating
dθ/(2π) are exactly those used for the measured pair. Include the factor i/4
once in the incident moments. The same vector works at every target point.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.Optimality.AngularParity.Disk (pointKernel cylindrical signedFactor)
open Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial.SignedGraf (band in_band band_step cost sourceMode weighted moments density)


variable {H : Profile} {S : Field} {k A a : ℝ}

theorem kernel_measurable (d : Relations H) (hk : 0 < k) (x : Plane) :
    Measurable (freeKernel H k x) := by
  have he (y : Plane) : k*‖y-x‖ = |k*‖y-x‖| :=
    (abs_of_nonneg (mul_nonneg hk.le (norm_nonneg _))).symm
  have hf : Measurable (fun y : Plane ↦ k*‖y-x‖) := by fun_prop
  have hh := (show Measurable (fun _ : Plane ↦ Complex.I/4) from measurable_const).mul
    ((zero_measurable d).comp hf)
  unfold freeKernel
  simpa only [Pi.mul_def,Function.comp_def,← he] using! hh

def term (H : Profile) (k : ℝ) (S : Field) (N : ℕ) (x y : Plane) :=
  truncation H k (radius y) (bearing y) x N*S y

theorem trial_identity (d : Relations H) (hk : 0 < k)
    (hi : Integrable S) (hb : ∀ y n, ‖H n (k*radius y)‖ ≤ cost A k n)
    (N : ℕ) (x : Plane) :
    Integrable (term H k S N x) ∧
      synthesisValue (incoming k) (trial H k S N) x = ∫ y, term H k S N x y := by
  let U := fun j y ↦ component k x j * weighted H k radius bearing (amplitude S) j y
  have hu (j : ℤ) : Integrable (U j) :=
    (SignedGraf.weighted_control d hk radius_cont radius_min bearing_meas
      (amplitude_int hi) hb j).1.const_mul _
  have he : term H k S N x = fun y ↦ ∑ j ∈ band N, U j y := by
    funext y
    simp only [term,truncation,Finset.sum_mul,U,phase_matching,weighted,amplitude,mul_assoc]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ ↦ hu j),?_⟩
  rw [trial,density,plane_packet hk,integral_finsetSum _ (fun j _ ↦ hu j)]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  exact (integral_const_mul _ _).symm

theorem trial_cost (d : Relations H) (hA : 0 < A) (hk : 0 < k)
    (hi : Integrable S) (hb : ∀ y n, ‖H n (k*radius y)‖ ≤ cost A k n) (N : ℕ) :
    ‖trial H k S N‖ ≤
      Real.sqrt (2*π * (2*(N:ℝ)+1)) * (cost A k N * ∫ y, ‖S y‖) := by
  have hh := SignedGraf.density_energy d hA hk radius_cont radius_min
    bearing_meas (amplitude_int hi) hb N
  have hc : 0 ≤ cost A k N := by unfold cost; positivity
  have hn : 0 ≤ cost A k N * ∫ y, ‖amplitude S y‖ :=
    mul_nonneg hc (integral_nonneg (fun _ ↦ norm_nonneg _))
  have he := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by positivity),Real.sqrt_sq hn] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (amplitude_mass hi) hc) (Real.sqrt_nonneg _))

theorem trial_error (h : Nicholson H) (d : Relations H) (hg : GrafFormula H)
    (ha : 0 < a) (hk : a ≤ k) (hS : Annular S) (hi : Integrable S)
    (hb : ∀ y n, ‖H n (k*radius y)‖ ≤ cost A k n)
    {N : ℕ} (hN : 16*k ≤ (N:ℝ)) {x : Plane} (hx : ‖x‖ ≤ 9/8) :
    Integrable (fun y ↦ freeKernel H k x y*S y) ∧
      ‖freeField H k S x-synthesisValue (incoming k) (trial H k S N) x‖ ≤
        tailCost a*decay^N * ∫ y, ‖S y‖ := by
  let U := fun y ↦ freeKernel H k x y*S y
  let V := term H k S N x
  have hk₀ := ha.trans_le hk
  obtain ⟨hv,he⟩ := trial_identity d hk₀ hi hb N x
  have hm : AEStronglyMeasurable U volume :=
    (kernel_measurable d hk₀ x).aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hh (y) : ‖(U-V) y‖ ≤ tailCost a*decay^N * ‖S y‖ := by
    simp only [Pi.sub_apply,U,V,term,annular_identity hS,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (annular_error h hg ha hk (radius_min y) hx (bearing y) hN) (norm_nonneg _)
  have hw : Integrable (U-V) := (hi.norm.const_mul _).mono'
    (hm.sub hv.aestronglyMeasurable) (Eventually.of_forall hh)
  have hu : Integrable U := by
    rw [← sub_add_cancel U V]
    exact hw.add hv
  refine ⟨hu,?_⟩
  rw [he]
  change ‖(∫ y, U y)-∫ y, V y‖ ≤ _
  rw [← integral_sub hu hv,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hw.norm (hi.norm.const_mul _) hh)

#print axioms kernel_measurable
#print axioms trial_identity
#print axioms trial_cost
#print axioms trial_error

end Helmholtz.Direct.Comparison
end
