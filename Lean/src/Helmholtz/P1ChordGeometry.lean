import Helmholtz.P1Observation
import Helmholtz.Concentration

/-!
Class C. Lemma 5.9, source/main.tex 3171–3188.
Actual chord endpoints and the uniform lower bound on chord length.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open Helmholtz.Concentration Set Metric Real
set_option maxHeartbeats 850000

def valid : Set Pair := {z | z.1 ∈ Icc (-(π/2)) (3*π/2) ∧ |z.2| ≤ 1/5}
def halfChord (z : Pair) := √(1/9 - z.2^2)
def foot (z : Pair) : Plane := !₂[-z.2*sin z.1,z.2*cos z.1]
def endpoint (z : Pair) (r : ℝ) := foot z + r • direction z.1
def start (z : Pair) := endpoint z (-halfChord z)
def finish (z : Pair) := endpoint z (halfChord z)

theorem endpoint_norm (z : Pair) (r : ℝ) :
    ‖endpoint z r‖^2 = z.2^2 + r^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  change (-z.2*sin z.1 + r*cos z.1)^2 + (z.2*cos z.1 + r*sin z.1)^2 = _
  linear_combination (z.2^2+r^2)*Real.sin_sq_add_cos_sq z.1

theorem direction_norm (θ : ℝ) : ‖direction θ‖ = 1 := by
  have h : ‖direction θ‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (direction θ)]

theorem halfChord_bounds {z : Pair} (hz : z ∈ valid) :
    (halfChord z)^2 = 1/9 - z.2^2 ∧ 1/4 ≤ halfChord z ∧ halfChord z ≤ 1/3 := by
  have hp := pow_le_pow_left₀ (abs_nonneg _) hz.2 2
  rw [sq_abs] at hp
  have he : 1/9 - z.2^2 ≥ 0 := by linarith
  unfold halfChord
  refine ⟨Real.sq_sqrt he,Real.le_sqrt_of_sq_le (by linarith),?_⟩
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith⟩

theorem chord_endpoints {z : Pair} (hz : z ∈ valid) :
    start z ∈ closedBall (0:Plane) (1/3) ∧ finish z ∈ closedBall (0:Plane) (1/3) := by
  obtain ⟨he,_⟩ := halfChord_bounds hz
  simp only [mem_closedBall,dist_zero_right,start,finish]
  constructor <;> nlinarith [endpoint_norm z (-halfChord z),endpoint_norm z (halfChord z)]

theorem chord_vec (z : Pair) : finish z - start z = (2*halfChord z) • direction z.1 := by
  unfold finish start endpoint
  module

theorem chord_direction {z : Pair} (hz : z ∈ valid) :
    ‖finish z - start z‖ • direction z.1 = finish z - start z ∧
    1/2 ≤ ‖finish z - start z‖ ∧ ‖finish z - start z‖ ≤ 1 := by
  obtain ⟨_,hl,hu⟩ := halfChord_bounds hz
  rw [chord_vec,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 2*halfChord z),
    direction_norm,mul_one]
  exact ⟨rfl,by linarith,by linarith⟩

theorem horizontal_endpoints {z : Pair} (hz : z ∈ valid) (hs : |sin z.1| < 1/8) :
    ((start z) 0 < -1/32 ∧ 1/32 < (finish z) 0) ∨
    ((finish z) 0 < -1/32 ∧ 1/32 < (start z) 0) := by
  have h₁ : |-z.2*sin z.1| ≤ 1/5*(1/8) := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul hz.2 hs.le (abs_nonneg _) (by norm_num)
  have h₂ := (halfChord_bounds hz).2.1
  have h₃ : 1/2 < |cos z.1| := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hs.le 2
    rw [sq_abs] at h
    nlinarith [Real.sin_sq_add_cos_sq z.1,sq_abs (cos z.1),abs_nonneg (cos z.1)]
  change (-z.2*sin z.1 + (-halfChord z)*cos z.1 < -1/32 ∧
      1/32 < -z.2*sin z.1 + halfChord z*cos z.1) ∨
    (-z.2*sin z.1 + halfChord z*cos z.1 < -1/32 ∧
      1/32 < -z.2*sin z.1 + (-halfChord z)*cos z.1)
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₁
  rcases lt_abs.mp h₃ with h|h
  · left
    constructor <;> nlinarith
  right
  constructor <;> nlinarith

#print axioms endpoint_norm
#print axioms direction_norm
#print axioms halfChord_bounds
#print axioms chord_endpoints
#print axioms chord_vec
#print axioms chord_direction
#print axioms horizontal_endpoints
end Helmholtz.P1ChordArea
end
