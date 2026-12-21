import WFC1Variation
import WFC1Physical
import WFC2Resolvent

/-! Section 6, TeX 2285–2311. Every angular derivative uses exactly
the background resolvent, Q_N, and the bilinear testing map of the path
kernel. No constant depending on the angle is introduced. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable (M : Model ℂ) (N k : ℝ) (F : DiskOp) {B : ℂ → ℂ}

def matrix (b : ℝ) : Kernel Angle := angularMatrix k
  (sourceOp (physicalV M N b) (mediumGreen M N F b)) ((k:ℂ)^2 * gamma)

def probeAt (x : Angle) : Waves area →L[ℝ] ℂ :=
  (testing k⁻¹ gamma (total M F k⁻¹ (x+az π))).restrictScalars ℝ

def field (b : ℝ) := (mediumGreen M N F b).restrictScalars ℝ

def pert := (waveOp area coordinates M N).restrictScalars ℝ

theorem field_zero : field M N F 0 = (R M F).restrictScalars ℝ := by
  simp only [field,mediumGreen,physicalV,zero_smul,add_zero,R]

theorem perturbed_field (b : ℝ) (y : Angle) :
    Original.total (field M N F) (pert M N) ((baseOp area coordinates M).restrictScalars ℝ)
      (beam k y) b = totalBeam M N k F b y := rfl

theorem probe_apply (x : Angle) (u : Waves area) :
    probeAt M k F x u = ((k:ℂ)^2 * gamma) * bilinear (total M F k⁻¹ (x+az π)) u := by
  change testing _ _ _ _ = _
  rw [testing_apply,inv_pow,inv_inv,Complex.real_smul,Complex.ofReal_pow,mul_assoc]

theorem response (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hg : GPSDirect k⁻¹ F) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates k⁻¹ B))
    (hv : ∀ b ∈ opened N, GPSProfile (M.profileV N b))
    (b : ℝ) (h : b ∈ opened N) (x y : Angle) :
    matrix M N k F b x y = matrix M N k F 0 x y +
      b • probeAt M k F x (pert M N (totalBeam M N k F b y)) := by
  have h₀ := opened_mem N 0 hN (by rw [abs_zero]; positivity)
  have hr (u : Waves area) := physical_resolvent M N k F hk hg hv 0 h₀ b h u
  have he : mediumGreen M N F 0 = R M F := by
    simp only [mediumGreen,physicalV,zero_smul,add_zero,R]
  simp only [he,sub_zero] at hr
  have hh := angular_change M bg hb (inv_pos.mpr (zero_lt_one.trans_le hk))
    (inv_le_one_of_one_le₀ hk) hg hu hf (waveOp area coordinates M N)
      (mediumGreen M N F b) b ((k:ℂ)^2 * gamma) hr x y
  rw [probe_apply,add_comm,← sub_eq_iff_eq_add]
  simp only [inv_inv] at hh
  simp only [matrix,he,show physicalV M N 0 = baseOp area coordinates M by
    simp [physicalV]]
  exact hh

set_option maxHeartbeats 1000000 in
theorem angular_born (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hg : GPSDirect k⁻¹ F) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates k⁻¹ B))
    (hv : ∀ b ∈ opened N, GPSProfile (M.profileV N b))
    (x y : Angle) (n : ℕ) :
    iteratedDeriv (n+1) (fun b => matrix M N k F b x y) 0 =
      ((n+1).factorial : ℝ) • probeAt M k F x
        (pert M N (((((R M F).restrictScalars ℝ).comp (pert M N))^n)
          (total M F k⁻¹ y))) := by
  have h₀ := opened_mem N 0 hN (by rw [abs_zero]; positivity)
  have h := Original.born_at_zero (field M N F) (pert M N)
    ((baseOp area coordinates M).restrictScalars ℝ) (beam k y) (opened_open N) h₀
    (physical_resolvent M N k F hk hg hv) ((probeAt M k F x).comp (pert M N))
    (fun b => matrix M N k F b x y)
    (fun b h => response M N k F bg hb hk hN hg hu hf hv b h x y) n
  rw [perturbed_field,totalBeam_zero,field_zero,comp_apply] at h
  exact h

#print axioms field_zero
#print axioms perturbed_field
#print axioms probe_apply
#print axioms response
#print axioms angular_born
end Helmholtz.Instability.P1HS.Cone.WFC1

