import Helmholtz.P1S4Evolution
import Helmholtz.P1Freeze

/-! Lemma 4.4, C. A first-moment bound growing linearly in
time on the free orbit yields the quadratic freezing error by
a signed-time mean value argument. -/
noncomputable section
open NormedSpace ContinuousLinearMap Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct
namespace Helmholtz.P1S4Evolution

def orbit (A B : Op) (u : State) (s t : ℝ) := product A B s t u

theorem orbit_derivative (A B : Op) (u : State) (s t : ℝ) :
    HasDerivAt (orbit A B u s)
      (Complex.I • wave A (s-t) ((B-A) (wave B t u))) t := by
  let F : Op →L[ℝ] State := (ContinuousLinearMap.apply ℂ State u).restrictScalars ℝ
  exact F.hasFDerivAt.comp_hasDerivAt t (difference A B s t)

theorem duhamel {A : Op} (ha : IsSelfAdjoint A) (B : Op) (u : State)
    {D h : ℝ} (hd : 0 ≤ D) (hh : 0 ≤ h)
    (hb : ∀ t, ‖(B-A) (wave B t u)‖ ≤ D*h*(1+‖t‖)) (s : ℝ) :
    ‖wave B s u - wave A s u‖ ≤ D*h*(1+‖s‖)^2 := by
  have hf (t : ℝ) : DifferentiableAt ℝ (orbit A B u s) t :=
    (orbit_derivative A B u s t).differentiableAt
  have he (t : ℝ) : ‖deriv (orbit A B u s) t‖ ≤ D*h*(1+‖t‖) := by
    rw [(orbit_derivative A B u s t).deriv,norm_smul,Complex.norm_I,one_mul]
    exact ((wave A (s-t)).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (wave_norm ha _)).trans (hb t))
  simpa only [orbit,product,sub_self,sub_zero,zero,one_mul,mul_one] using
    P1Freeze.duhamel _ hf hd hh he s

#print axioms orbit_derivative
#print axioms duhamel
end Helmholtz.P1S4Evolution
end
