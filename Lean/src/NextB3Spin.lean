import NextB3Rotate

/-! A rotating unit vector on the arclength line. Compute the angular
speed as a determinant and control all its derivatives through the
fourth derivatives of the component functions. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary Helmholtz.Paper.WKB
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo (basis_expand grad grad_eval)
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 1800000

variable {V : ℝ → Plane} {a A H D : ℝ} {F : Optics} {i : Fin 2} {x : Plane}

def speedOf (V : ℝ → Plane) (t : ℝ) := inner ℝ (deriv V t) (quarter (V t))
def turnCap (A : ℝ) := (2:ℝ)^3*A*A + 2^3*A*A

def Components (A : ℝ) (V : ℝ → Plane) :=
  ∀ i : Fin 2, Controlled 4 A (fun t => V t i)

theorem Components.diff (h : Components A V) : Differentiable ℝ V := by
  rw [show V = fun t => V t 0 • basisVec 0 + V t 1 • basisVec 1 from
    funext fun t => (basis_expand (V t)).symm]
  exact ((ctrl_diff (h 0)).smul (differentiable_const _)).add
    ((ctrl_diff (h 1)).smul (differentiable_const _))

theorem Components.partial (h : Components A V) (i : Fin 2) :
    Controlled 3 A (fun t => deriv V t i) := by
  have he : deriv (fun t => V t i) = fun t => deriv V t i := by
    funext t
    let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (L.hasFDerivAt.comp_hasDerivAt t (h.diff t).hasDerivAt).deriv
  rw [← he]
  exact ctrl_next (h i)

theorem Components.turn (h : Components A V) : Controlled 3 (turnCap A) (speedOf V) := by
  have he : speedOf V = fun t => deriv V t 1 * V t 0 - deriv V t 0 * V t 1 := by
    funext t
    change inner ℝ (deriv V t) (!₂[-(V t 1),V t 0] : Plane) = _
    simp [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
    <;> ring
  rw [he]
  exact ctrl_minus ((h.partial 1).multiply (h 0).down) ((h.partial 0).multiply (h 1).down)

theorem spin_derivative (hd : Differentiable ℝ V) (hu : ∀ x, ‖V x‖ = 1) (t : ℝ) :
    HasDerivAt V (speedOf V t • quarter (V t)) t := by
  have hv := (hd t).hasDerivAt
  have he : HasDerivAt (fun z => inner ℝ (V z) (V z)) 0 t := by
    apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => by dsimp only; rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have hh := (pair_derivative hv hv).unique he
  rw [real_inner_comm (V t) (deriv V t)] at hh
  have hs := orthogonal_formula (a:=1) (by rw [hu t,one_pow,one_mul] :
      (1:ℝ)*‖V t‖^2 = 1) (show inner ℝ (V t) (deriv V t) = 0 by linarith)
  rw [one_mul] at hs
  rw [speedOf,← hs]
  exact hv

def cursor (F : Optics) (x : Plane) (a : ℝ) (t : ℝ) :=
  a⁻¹ • grad (slab F 0 t) x

def InitialJets (F : Optics) (D H : ℝ) :=
  ∀ x ∈ InDisk D, ∀ i : Fin 2, Controlled 4 H (fun t => fderiv ℝ (slab F 0 t) x (basisVec i))

theorem InitialJets.components (h : InitialJets F D H) (hx : x ∈ InDisk D)
    {u : ℝ} (hu : 0 < u) (ha : u ≤ a) :
    Components (u⁻¹*H) (cursor F x a) := by
  intro i
  have h₀ := (norm_nonneg _).trans ((h x hx i).value 0)
  have hv := ctrl_scale a⁻¹ (h x hx i)
  have he : (fun t => cursor F x a t i) =
      scaleBy a⁻¹ (fun t => fderiv ℝ (slab F 0 t) x (basisVec i)) := by
    funext t
    fin_cases i <;> simp [cursor,scaleBy,grad]
  rw [he]
  apply hv.mono
  rw [abs_of_pos (inv_pos.mpr (hu.trans_le ha))]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hu ha) h₀

theorem projection_cursor {q : PairX} (F : Optics) (ha : 0 < a) :
    firstModel F q = fun t => a * inner ℝ (cursor F q.1 a t) (unitSecant q) := by
  funext t
  rw [firstModel,cursor,real_inner_smul_left,grad_eval,mul_inv_cancel_left₀ ha.ne']

#print axioms Components.turn
#print axioms spin_derivative
#print axioms InitialJets.components
end Helmholtz.Simple.Upper.Adaptive
end
