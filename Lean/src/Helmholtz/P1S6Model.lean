import Helmholtz.P1S6Extend
import Helmholtz.P1S6EnergyLaw
import Helmholtz.P1S6Unlift

/-! Lemma 6.3, lines 2513–2555. Class C. Canonical choice of smooth trajectories for every compact smooth background and oscillatory amplitude. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Model (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  r : E → ℝ
  χ : E → ℝ
  ℓ : E →L[ℝ] ℝ
  norm : ‖ℓ‖ ≤ 1
  sr : ContDiff ℝ ∞ r
  cr : HasCompactSupport r
  sc : ContDiff ℝ ∞ χ
  cc : HasCompactSupport χ

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

def Q (N : ℝ) := ripple M.ℓ M.χ N

omit [FiniteDimensional ℝ E] in
theorem sq (N : ℝ) : ContDiff ℝ ∞ (M.Q N) :=
  ripple_smooth M.sc M.ℓ N

omit [FiniteDimensional ℝ E] in
theorem cq (N : ℝ) : HasCompactSupport (M.Q N) :=
  HasCompactSupport.mul_right (f':=fun x => Real.cos (N*M.ℓ x)) M.cc

include lee in
theorem trajectories (N : ℝ) :
    ∃ φ : ℝ → Phase E → E × E, ContDiff ℝ ∞ (Function.uncurry φ) ∧
      (∀ x, φ 0 x = project x) ∧
      ∀ t x, HasDerivAt (fun s => φ s x)
        (velocity (riesz E) M.r (M.Q N) (par x) (φ t x)) t :=
  physical_solution lee riesz_le M.sr M.cr (M.sq N) (M.cq N)

def orbit (N : ℝ) := Classical.choose (M.trajectories lee N)
def Φ (N : ℝ) := extend (M.orbit lee N)

theorem smooth (N : ℝ) : ContDiff ℝ ∞ (Function.uncurry (M.orbit lee N)) :=
  (Classical.choose_spec (M.trajectories lee N)).1

theorem initial (N : ℝ) (x : Phase E) : M.orbit lee N 0 x = project x :=
  (Classical.choose_spec (M.trajectories lee N)).2.1 x

theorem equation (N t : ℝ) (x : Phase E) :
    HasDerivAt (fun s => M.orbit lee N s x)
      (velocity (riesz E) M.r (M.Q N) (par x) (M.orbit lee N t x)) t :=
  (Classical.choose_spec (M.trajectories lee N)).2.2 t x

theorem smooth_phase (N : ℝ) : ContDiff ℝ ∞ (Function.uncurry (M.Φ lee N)) :=
  extend_smooth (M.smooth lee N)

theorem init_phase (N : ℝ) (x : Phase E) : M.Φ lee N 0 x = x := by
  unfold Φ extend
  rw [M.initial]
  rfl

theorem parameter (N t : ℝ) (x : Phase E) : par (M.Φ lee N t x) = par x := rfl

#print axioms Q
#print axioms sq
#print axioms cq
#print axioms trajectories
#print axioms orbit
#print axioms Φ
#print axioms smooth
#print axioms initial
#print axioms equation
#print axioms smooth_phase
#print axioms init_phase
#print axioms parameter
end Model
end Helmholtz.Instability.P1Flow

