import NextB1Jacobi
import WFB1NormalizedVelocity

/-! A single total choice of the affine endpoint solution, independent
of the observation radius. Whenever the disk is simple the choice is
unique. The flip includes the velocity sign and the curvature profile. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components metric_speed stationary)
open Helmholtz.WFB1.Rays (gauss gauss_regular)
open Helmholtz.WFB1.Jacobi (Path FieldAt)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2000000

abbrev Orbit := ℝ → Plane × Plane

def Connects (n : Medium) (x y : Plane) (Z : Orbit) :=
  (∃ v, solution n x v Z) ∧ (Z 1).1 = y

open Classical in
def link (n : Medium) (x y : Plane) : Orbit :=
  if h : ∃ Z, Connects n x y Z then h.choose else fun _ => (x,0)

def velocity (n : Medium) (x y : Plane) := (link n x y 0).2
def path (n : Medium) (x y : Plane) (t : ℝ) := (link n x y t).1
def distance (n : Medium) (x y : Plane) := initialSpeed n x (velocity n x y)

variable {n : Medium} {b d : ℝ} {x y v : Plane} {Z : Orbit}

structure ValidPair (n : Medium) (b : ℝ) (x y : Plane) : Prop where
  simple : SimpleDisc n b
  left : ‖x‖ ≤ b
  right : ‖y‖ ≤ b

theorem ValidPair.flip (h : ValidPair n b x y) : ValidPair n b y x :=
  ⟨h.simple,h.right,h.left⟩

theorem ValidPair.connected (h : ValidPair n b x y) : Connects n x y (link n x y) := by
  obtain ⟨F,E,hf,_,hu,_⟩ := h.simple.2.2 x (mem_closedBall_zero_iff.mpr h.left)
  obtain ⟨v,hv,_⟩ := hu y (mem_closedBall_zero_iff.mpr h.right)
  have hex : ∃ Z, Connects n x y Z :=
    ⟨F v,⟨v,(hf v).1⟩,(hf v).2.2.symm.trans hv.1⟩
  rw [link,dif_pos hex]
  exact hex.choose_spec

theorem ValidPair.sol (h : ValidPair n b x y) :
    solution n x (velocity n x y) (link n x y) := by
  obtain ⟨w,hw⟩ := h.connected.1
  rwa [velocity,hw.1]

theorem ValidPair.eq (h : ValidPair n b x y) (hz : solution n x v Z)
    (he : (Z 1).1 = y) : link n x y = Z :=
  match_orbits h.simple h.left ((congrArg norm h.connected.2).trans_le h.right) (h.connected.2.trans he.symm) h.sol hz

theorem ValidPair.start (h : ValidPair n b x y) : path n x y 0 = x :=
  congrArg Prod.fst h.sol.1
theorem ValidPair.stop (h : ValidPair n b x y) : path n x y 1 = y := h.connected.2
theorem ValidPair.inside (h : ValidPair n b x y) {t : ℝ} (ht : t ∈ I) :
    ‖path n x y t‖ ≤ b :=
  geodesic_chord_inside h.simple.2.1 h.simple.1 h.sol h.left
    ((congrArg norm h.connected.2).trans_le h.right) _ ht

theorem ValidPair.speed (h : ValidPair n b x y) (t : ℝ) :
    Real.sqrt (n.n (path n x y t)) * ‖(link n x y t).2‖ = distance n x y := by
  have he := congrArg Real.sqrt
    (metric_speed (h.simple.2.1.differentiable (by norm_num)) h.sol t)
  rw [Real.sqrt_mul (n.pos _).le,Real.sqrt_mul (n.pos x).le,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at he
  exact he

theorem ValidPair.positive (h : ValidPair n b x y) (he : x ≠ y) : 0 < distance n x y := by
  refine mul_pos (Real.sqrt_pos.mpr (n.pos _)) (norm_pos_iff.mpr ?_)
  intro hv
  have hs := h.sol
  rw [hv] at hs
  have hc : solution n x 0 (fun _ => (x,0)) := by
    refine ⟨rfl,?_⟩
    intro t
    simpa [Helmholtz.Convexity.accelerationTerm] using!
      (hasDerivAt_const t (x,(0:Plane)))
  have heq := (stationary (x:=x)
    (h.simple.2.1.differentiable (by norm_num))).unique hs hc
  have hend := h.connected.2
  rw [heq] at hend
  exact he hend

def back (Z : Orbit) (u : ℝ) := ((Z (1-u)).1,-(Z (1-u)).2)

theorem reverse_solution (hz : solution n x v Z) :
    solution n (Z 1).1 (-(Z 1).2) (back Z) := by
  let Y := fun s => Z (s+1)
  have hy : solution n (Z 1).1 (Z 1).2 Y := by
    refine ⟨by simp [Y],?_⟩
    intro t
    simpa only [one_smul,Function.comp_def,Y] using!
      (hz.2 (t+1)).scomp t ((hasDerivAt_id' t).add_const 1)
  have he : rescaleOrbit (-1) Y = back Z := by
    funext t
    simp only [rescaleOrbit,Y,back,neg_one_smul,neg_one_mul,sub_eq_add_neg,add_comm]
  simpa only [he,neg_one_smul] using scale_orbit hy (-1)

theorem ValidPair.reverse (h : ValidPair n b x y) :
    link n y x = back (link n x y) := by
  have hz := reverse_solution h.sol
  rw [h.connected.2] at hz
  exact h.flip.eq hz (by simpa only [back,sub_self,path] using h.start)

theorem ValidPair.symmetric (h : ValidPair n b x y) : distance n x y = distance n y x := by
  have he := h.speed 1
  rw [h.stop] at he
  unfold distance initialSpeed velocity
  rw [h.reverse,back,sub_zero,norm_neg]
  exact he.symm

theorem ValidPair.c1 (h : ValidPair n b x y) : ContDiff ℝ 1 (path n x y) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t => (components h.sol t).1.differentiableAt,?_⟩
  have he : deriv (path n x y) = fun t => (link n x y t).2 :=
    funext fun t => (components h.sol t).1.deriv
  rw [he]
  exact continuous_iff_continuousAt.mpr fun t => (components h.sol t).2.continuousAt

theorem ValidPair.length (h : ValidPair n b x y) :
    OpticalComparison.length (OpticalComparison.speed n) (path n x y) = distance n x y := by
  have he : deriv (path n x y) = fun t => (link n x y t).2 :=
    funext fun t => (components h.sol t).1.deriv
  rw [OpticalComparison.length,he]
  simp only [OpticalComparison.speed,h.speed]
  simp

#print axioms ValidPair.eq
#print axioms ValidPair.reverse
#print axioms ValidPair.symmetric
#print axioms ValidPair.length
end Helmholtz.Simple.Upper.Incoming.Boundary
end
