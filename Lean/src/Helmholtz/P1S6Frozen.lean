import Helmholtz.P1S6RingShell
import Helmholtz.P1S6Pin
import Helmholtz.P1S6Hierarchy

/-! Lemma 6.3, lines 2513–2555. Class C. The full symbols restrict to the genuine Hamilton trajectories on each b slice. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter P1Transport
open scoped Topology

def frozen (N b t : ℝ) (x : E × E) := M.orbit lee N t (pin b x)

theorem pin_flow (N b t : ℝ) (x : E × E) :
    M.Φ lee N t (pin b x) = pin b (M.frozen lee N b t x) := rfl

theorem frozen_smooth (N b : ℝ) : Continuous (Function.uncurry (M.frozen lee N b)) :=
  (M.smooth lee N).continuous.comp (continuous_fst.prodMk ((pin_cont b).comp continuous_snd))

theorem frozen_init (N b : ℝ) (x : E × E) : M.frozen lee N b 0 x = x :=
  M.initial lee N _

theorem frozen_ode (N b t : ℝ) (x : E × E) :
    HasDerivAt (fun s => M.frozen lee N b s x)
      (velocity (riesz E) M.r (M.Q N) b (M.frozen lee N b t x)) t :=
  M.equation lee N _ _

theorem frozen_group (N b t u : ℝ) (x : E × E) :
    M.frozen lee N b t (M.frozen lee N b u x) = M.frozen lee N b (u+t) x :=
  autonomous_group (velocity_smooth M.sr (M.sq N) b) (M.frozen_init lee N b)
    (M.frozen_ode lee N b) t u x

theorem frozen_energy (N b t : ℝ) (x : E × E) :
    M.p N (pin b (M.frozen lee N b t x)) = M.p N (pin b x) := by
  have h := energy_constant (contDiff_infty_iff_fderiv.mp M.sr).1
    (contDiff_infty_iff_fderiv.mp (M.sq N)).1 (fun s => M.frozen_ode lee N b s x) t 0
  rw [M.frozen_init] at h
  exact h

def Layer (N b : ℝ) := RingShell M.r (M.Q N) b

structure Admissible (N b : ℝ) : Prop where
  range : ∀ z, 1/2 ≤ medium M.r (M.Q N) b z ∧ medium M.r (M.Q N) b z ≤ 1
  radial : ∀ z, 1 ≤ 2 * medium M.r (M.Q N) b z + inner ℝ z (push M.r (M.Q N) b z)
  support : ∀ z, 1/2 < ‖z‖ → M.Q N z = 0

def rays {N b : ℝ} (adm : M.Admissible N b) : Rays (M.Layer N b) E :=
  makeRays M.sr (M.sq N) (M.frozen_init lee N b) (M.frozen_ode lee N b)
    (M.frozen_smooth lee N b) (fun z => (adm.range z).2) adm.radial

omit [FiniteDimensional ℝ E] in
theorem local_D (e : Fin 2 → E) (N b : ℝ) (x : E × E)
    (a : Phase E → ℝ) (h : ∀ᶠ y in 𝓝 x, a (pin b y) = 0) (j : ℕ) :
    M.D e j N a (pin b x) = 0 := by
  unfold D
  suffices hsum : ∀ v : Fin (j+1) → Fin 2, M.monomial e j v N a (pin b x) = 0 by
    simp [hsum]
  intro v
  unfold monomial
  rw [word_local h (frequencyWord e v) ?_,mul_zero]
  intro u hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  rfl

#print axioms frozen
#print axioms pin_flow
#print axioms frozen_smooth
#print axioms frozen_init
#print axioms frozen_ode
#print axioms frozen_group
#print axioms frozen_energy
#print axioms Layer
#print axioms rays
#print axioms local_D
end Model
end Helmholtz.Instability.P1Flow

