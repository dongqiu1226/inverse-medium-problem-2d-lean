import GeWKBWave

/-!
Lemma 5.2, lines 1508–1513 and 1527. Classification C.
Expand in each Cartesian coordinate. The frequency stays symbolic
until both diagonal entries have been added.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

variable {φ a c : ScalarField} {x : Plane} {k : ℝ}

theorem ansatz_deriv (hφ : LocalC φ x) (ha : LocalC a x) (hc : LocalC c x)
    (k : ℝ) (i : Fin 2) :
    dirOne (ansatz φ a c k) x i =
      pulse φ k x * (freq k * ((dirOne φ x i : ℝ) : ℂ)*mix k (a x) (c x) +
        mix k (dirOne a x i) (dirOne c x i)) := by
  have h := ((hφ.wave ha hc k).axis_jet i).first_unique
    ((pulse_jet hφ k i).mul (combination_jet ha hc k i))
  simp only [Function.comp_apply,lineAxis_zero] at h
  exact h.trans (by unfold mix; ring)

theorem ansatz_deriv₂ (hφ : LocalC φ x) (ha : LocalC a x) (hc : LocalC c x)
    (k : ℝ) (i : Fin 2) :
    dirTwo (ansatz φ a c k) x i =
      pulse φ k x *
      ((freq k)^2 * ((dirOne φ x i : ℝ) : ℂ)^2 * mix k (a x) (c x) +
        freq k * (((dirTwo φ x i : ℝ) : ℂ) * mix k (a x) (c x) +
          2*((dirOne φ x i : ℝ) : ℂ)*mix k (dirOne a x i) (dirOne c x i)) +
        mix k (dirTwo a x i) (dirTwo c x i)) := by
  have h := ((hφ.wave ha hc k).axis_jet i).second_unique
    ((pulse_jet hφ k i).mul (combination_jet ha hc k i))
  simp only [Function.comp_apply,lineAxis_zero] at h
  exact h.trans (by unfold mix; ring)

theorem eikonal_axes (φ : ScalarField) (x : Plane) :
    ‖grad φ x‖^2 = (dirOne φ x 0)^2 + (dirOne φ x 1)^2 := by
  rw [coord_norm]
  simp [grad,dirOne]

theorem along_axes (φ a : ScalarField) (x : Plane) :
    fderiv ℝ a x (grad φ x) =
      dirOne φ x 0 * dirOne a x 0 + dirOne φ x 1 * dirOne a x 1 := by
  have hu := congrArg (fderiv ℝ a x) (basis_expand (grad φ x))
  simpa [grad,dirOne,smul_eq_mul] using hu.symm

theorem transfer_axes {Y : Velocity} (hy : Y x = grad φ x) (a : ScalarField) :
    transfer Y (laplace φ x) a x =
      (dirTwo φ x 0+dirTwo φ x 1)*a x +
      2*(dirOne φ x 0 * dirOne a x 0 + dirOne φ x 1 * dirOne a x 1) := by
  rw [transfer,WKB.transport,hy,along_axes,laplace_two,add_comm] <;> rfl

theorem complexLaplace_two (f : Plane → ℂ) (x : Plane) :
    complexLaplace f x = dirTwo f x 0 + dirTwo f x 1 := by
  rw [complexLaplace,LocalResolvent.lap,Fin.sum_univ_two] <;> rfl

#print axioms ansatz_deriv
#print axioms ansatz_deriv₂
#print axioms eikonal_axes
#print axioms along_axes
#print axioms transfer_axes
#print axioms complexLaplace_two
end Helmholtz.Paper.WKB
end
