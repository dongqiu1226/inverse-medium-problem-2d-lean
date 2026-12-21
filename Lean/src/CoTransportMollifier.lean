import SmoothApprox

/-! Paper 1516–1525. A fixed ball kernel in dilated coordinates.
The classical convolution identities below involve no transport field,
bounds or high-frequency parameters. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

abbrev ScalarField := Plane → ℝ
abbrev Velocity := Plane → Plane

def blend (w b : ScalarField) (ε : ℝ) (x : Plane) :=
  average w (fun z ↦ b (x - ε • z))

def transport (Y : Velocity) (b : ScalarField) (x : Plane) :=
  fderiv ℝ b x (Y x)

def derivativeMass (w : ScalarField) :=
  ∫ z : Plane, ‖fderiv ℝ w z‖

/-- Classical convolution calculus. The first derivative acts on b and
the second derivative acts on w. No second derivative of b is used. -/
def ConvolutionRules : Prop :=
  ∀ (w b : ScalarField), ContDiff ℝ ∞ w → HasCompactSupport w →
    ContDiff ℝ 1 b → ∀ ε : ℝ, 0 < ε →
    ContDiff ℝ ∞ (blend w b ε) ∧
    ∀ x v : Plane,
      fderiv ℝ (blend w b ε) x v =
        average w (fun z ↦ fderiv ℝ b (x-ε • z) v) ∧
      ∀ u : Plane, fderiv ℝ (fderiv ℝ (blend w b ε)) x u v =
        ε⁻¹ * ∫ z : Plane, fderiv ℝ w z u *
          (fderiv ℝ b (x-ε • z) v - fderiv ℝ b x v)

/-- All bounds are local to the ball of translations, after extending the
amplitudes off the optical annulus. They do not require a Lipschitz Db. -/
def TransportData (Y : Velocity) (b : ScalarField) (x : Plane) (ε A : ℝ) :=
  DifferentiableAt ℝ Y x ∧ ‖fderiv ℝ Y x‖ ≤ A ∧
  ∀ y : Plane, ‖y-x‖ ≤ ε →
    |b y| ≤ A ∧ ‖fderiv ℝ b y‖ ≤ A ∧ ‖Y y‖ ≤ A ∧
    |b y - b x| ≤ A*‖y-x‖ ∧ ‖Y y-Y x‖ ≤ A*‖y-x‖ ∧
    |transport Y b y - transport Y b x| ≤ A*‖y-x‖

variable {w b : ScalarField} {Y : Velocity} {x y : Plane} {ε A : ℝ}

theorem dilated_ball (he : 0 < ε) (x : Plane) {z : Plane} (hz : ‖z‖ ≤ 1) :
    ‖(x-ε • z)-x‖ ≤ ε := by
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos he]
  exact mul_le_of_le_one_right he.le hz

theorem derivative_supported (hw : LocalWeight w 1) {z : Plane} (hz : 1 < ‖z‖) :
    fderiv ℝ w z = 0 := by
  have h : w =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [continuous_norm.continuousAt (x:=z) (lt_mem_nhds hz)] with y hy
    by_contra hn
    exact (not_lt_of_ge (hw.radius hn)) hy
  rw [h.fderiv_eq]
  simp

theorem derivative_integrable (hw : LocalWeight w 1) (hs : ContDiff ℝ ∞ w) :
    Integrable (fun z ↦ ‖fderiv ℝ w z‖) volume := by
  apply (hs.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! hn
  exact hz (by simp [derivative_supported hw hn])

theorem derivative_mass_nonneg (w : ScalarField) : 0 ≤ derivativeMass w :=
  integral_nonneg (fun _ ↦ norm_nonneg _)

#print axioms dilated_ball
#print axioms derivative_supported
#print axioms derivative_integrable
#print axioms derivative_mass_nonneg
end Helmholtz.Paper.WKB
end
