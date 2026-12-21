import WFC2AngularMatrix
import P1S6Canonical

/-! TeX 2281–2295 and 2489–2509, C. Match the stationary operator on the
same disk to the measured difference on [0,2π)². The only data interface
below is the physical plane-wave volume representation for each medium. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProduct Real ComplexConjugate
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (N k : ℝ) (F : DiskOp)

def totalBeam (u : ℝ) (y : Angle) :=
  beam k y + mediumGreen M N F u (physicalV M N u (beam k y))

theorem totalBeam_zero (y : Angle) :
    totalBeam M N k F 0 y = total M F k⁻¹ y := by
  simp only [totalBeam,total,mediumGreen,physicalV,zero_smul,add_zero,inv_inv,R]

def measuredKernel (u : ℝ) : Kernel Angle :=
  angularMatrix k (sourceOp (physicalV M N u) (mediumGreen M N F u)) (amplitude k)

def matrixHS (u : ℝ) : Columns ι (Waves arc) :=
  kernelMap arc basis (angularMatrix k
    (sourceOp (physicalV M N u) (mediumGreen M N F u)) (1 * ((k:ℂ)^2 * gamma)))

theorem matrixHS_eq (u : ℝ) :
    includeHS basis (matrixHS basis M N k F u) = scatter M N k⁻¹ F u - 1 := by
  rw [matrixHS,stationary_kernel,one_smul,scatter,inv_inv]

theorem measuredHS_eq (hk : 0 < k) (u : ℝ) :
    kernelMap arc basis (measuredKernel M N k F u) =
      alpha k • matrixHS basis M N k F u := by
  apply faithful basis
  rw [include_smul,matrixHS_eq,measuredKernel,physical_kernel _ _ _ _ hk,scatter,inv_inv]

theorem measuredKernel_apply (u : ℝ) (x y : Angle) :
    measuredKernel M N k F u x y =
      amplitude k * ∫ z, conj (planePhase k (coordinates z) x) *
        (physicalV M N u (totalBeam M N k F u y)) z ∂area := by
  change amplitude k * inner ℂ (beam k x) (physicalV M N u (totalBeam M N k F u y)) = _
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [beam_value k x] with z hz
  rw [hz,RCLike.inner_apply,mul_comm]

def PlaneReadout (u : ℝ) (p : Pattern) : Prop :=
  ∀ᵐ z ∂arcPair, p z = amplitude k * ∫ w, conj (planePhase k (coordinates w) (az z.1)) *
    (physicalV M N u (totalBeam M N k F u (az z.2))) w ∂area

theorem readout_kernel {u : ℝ} {p : Pattern} (hp : PlaneReadout M N k F u p) :
    ∀ᵐ z ∂arcPair, p z = measuredKernel M N k F u (az z.1) (az z.2) := by
  filter_upwards [hp] with z hz
  rw [measuredKernel_apply]
  exact hz

theorem measured_difference (hk : 0 < k) (A : Forward) (m n : Medium) (u v : ℝ)
    (hm : PlaneReadout M N k F u (A m k)) (hn : PlaneReadout M N k F v (A n k)) :
    mismatch A m n k = ‖alpha k‖ *
      ‖matrixHS basis M N k F u - matrixHS basis M N k F v‖ := by
  rw [mismatch_hs basis A m n k _ _ (readout_kernel M N k F hm) (readout_kernel M N k F hn),
    measuredHS_eq basis M N k F hk,measuredHS_eq basis M N k F hk,← smul_sub,norm_smul]

#print axioms totalBeam_zero
#print axioms matrixHS_eq
#print axioms measuredHS_eq
#print axioms measuredKernel_apply
#print axioms PlaneReadout
#print axioms readout_kernel
#print axioms measured_difference
end Cone
end Helmholtz.Instability.P1HS