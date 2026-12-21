import HourCTestDeriv

/-!
Differentiation of the actual oscillating multiplier. For general e
the correction is a μ Im(e). In particular its horizontal component
vanishes. We use the same convention hD = −i h ∂ as in the paper.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open RigidStrip (diff diff_mul diff_smooth lap_sides)

def oscillation (N : ℝ) (a : ℤ) (z : ℂ) :=
  Complex.exp (((a:ℂ)*((N*z.im:ℝ):ℂ))*Complex.I)

theorem osc_smooth (N : ℝ) (a : ℤ) : ContDiff ℝ ∞ (oscillation N a) := by
  have hf : ContDiff ℝ ∞ (fun z : ℂ => ((N*z.im:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun z : ℂ => N*z.im) from contDiff_const.mul Complex.imCLM.contDiff)
  exact ((contDiff_const.mul hf).mul contDiff_const).cexp

theorem osc_diff (N : ℝ) (a : ℤ) (e z : ℂ) :
    diff e (oscillation N a) z =
      oscillation N a z * ((a:ℂ)*((N*e.im:ℝ):ℂ)*Complex.I) := by
  have hs : HasDerivAt (fun t : ℝ => z+t • e) e 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z
  have hd : HasDerivAt (fun t : ℝ => (z+t • e).im) e.im 0 := by
    simpa only [one_mul,Complex.add_im,Complex.smul_im,smul_eq_mul] using!
      ((hasDerivAt_id' (0:ℝ)).mul_const e.im).const_add z.im
  have he := ((((hd.const_mul N).ofReal_comp).const_mul (a:ℂ)).mul_const Complex.I).cexp
  have hw := (((osc_smooth N a).differentiable (by simp) (z+(0:ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hs)
  simpa only [diff,oscillation,zero_smul,add_zero] using hw.unique he

def modTest (N : ℝ) (a : ℤ) (f : CompactTest) : CompactTest :=
  ⟨⟨oscillation N a * (f.val : ℂ → ℂ), (osc_smooth N a).continuous.mul f.val.continuous⟩,
    (osc_smooth N a).mul f.property.1,by
      intro z hz
      change oscillation N a z * f.val z = 0
      rw [f.property.2 _ hz,mul_zero]⟩

variable (M : Model ℂ) (hl : ∀ z, M.ℓ z = z.im)

include hl in
theorem mod_insert (N : ℝ) (a : ℤ) (f : CompactTest) :
    multiply (character M N a) (insertTest f) = insertTest (modTest N a f) := by
  change pointwise area (character M N a) (embed area (f.val.comp coordinates)) = _
  rw [pointwise_embed,insertTest]
  congr 1
  apply ContinuousMap.ext
  intro z
  simp only [ContinuousMap.mul_apply,ContinuousMap.comp_apply,character,
    ContinuousMap.coe_mk,hl]
  rfl

theorem mod_derivative (N h : ℝ) (e : ℂ) (a : ℤ) (f : CompactTest) :
    derivativeTest h e (modTest N a f) =
      modTest N a (sumTest (derivativeTest h e f)
        (scaleTest (((a:ℝ)*(h*N)*e.im:ℝ):ℂ) f)) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  change (-Complex.I*(h:ℂ)) * diff e (oscillation N a * (f.val : ℂ → ℂ)) z =
    oscillation N a z * ((-Complex.I*(h:ℂ))*diff e f.val z +
      (((a:ℝ)*(h*N)*e.im:ℝ):ℂ)*f.val z)
  rw [diff_mul e (osc_smooth N a) f.property.1,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,
    osc_diff]
  push_cast
  linear_combination (-(h:ℂ)*(a:ℂ)*(N:ℂ)*(e.im:ℂ)*oscillation N a z*f.val z) * Complex.I_sq

include hl in
theorem derivative_modulation (N h : ℝ) (e : ℂ) (a : ℤ) (u : X) (hu : u ∈ tests) :
    derivOp h e (multiply (character M N a) u) =
    multiply (character M N a) (derivOp h e u + ((a:ℝ)*(h*N)*e.im) • u) := by
  obtain ⟨f,rfl⟩ := hu
  have hscale (b : ℝ) (v : X) : (b:ℂ) • v = b • v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (b:ℂ) v, Lp.coeFn_smul b v] with z hc hr
    rw [hc,hr,Pi.smul_apply,Pi.smul_apply,Complex.coe_smul]
  rw [mod_insert M hl,deriv_op,mod_derivative,← mod_insert M hl,insert_sum,
    insert_scale,hscale,deriv_op]

theorem deriv_square (h : ℝ) (e : ℂ) (f : CompactTest) (z : ℂ) :
    (derivativeTest h e (derivativeTest h e f)).val z =
      -(h^2:ℝ) • diff e (diff e f.val) z := by
  change (-Complex.I*(h:ℂ)) * diff e (fun y => (-Complex.I*(h:ℂ))*diff e f.val y) z = _
  rw [diff_scalar _ _ (diff_smooth _ f.property.1),Complex.real_smul]
  push_cast
  linear_combination ((h:ℂ)^2*diff e (diff e f.val) z) * Complex.I_sq

theorem kinetic_split (h : ℝ) (f : CompactTest) :
    freeDifferential h f =
      derivOp h 1 (derivOp h 1 (insertTest f)) +
      derivOp h Complex.I (derivOp h Complex.I (insertTest f)) - insertTest f := by
  rw [deriv_op,deriv_op,deriv_op,deriv_op]
  unfold freeDifferential insertTest
  rw [← map_add,← map_sub]
  congr 1
  apply ContinuousMap.ext
  intro z
  simp only [kineticDisk,ContinuousMap.coe_mk,ContinuousMap.sub_apply,ContinuousMap.add_apply,
    ContinuousMap.comp_apply,deriv_square,kinetic,lap_sides f.property.1,smul_add]

#print axioms osc_diff
#print axioms derivative_modulation
#print axioms kinetic_split
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
