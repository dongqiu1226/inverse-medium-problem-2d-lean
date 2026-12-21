import P1S5TaylorAt
import P1S5SpatialList

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3072–3081.
Angular array for the spatial derivative of the generator.
The intercept is linear in the spatial point.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Flow Helmholtz.P1S5Angular Real Set Metric Filter MeasureTheory
open scoped Topology
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1600000

def rotated (v : Plane) (i : ℕ) (θ : ℝ) : ℂ :=
  (intercept v (θ+(i:ℝ)*(π/2)):ℝ)

def rawGrad (a : GeneratorData) (k l : ℕ) (v : Plane) (θ : ℝ) :=
  ∑ i ∈ Finset.range (l+1), ((l.choose i):ℂ)*rotated v i θ * a (k+1) (l-i)

variable {d k l : ℕ} {a : ℝ → GeneratorData}

theorem rotated_deriv (v : Plane) (i : ℕ) (θ : ℝ) :
    HasDerivAt (rotated v i) (rotated v (i+1) θ) θ := by
  let r := (i:ℝ)*(π/2)
  have h := (hasDerivAt_id' θ).add_const r
  have hd := ((h.cos.const_mul (v 1)).sub (h.sin.const_mul (v 0))).ofReal_comp
  apply hd.congr_deriv
  unfold rotated intercept
  rw [Nat.cast_succ,show θ+((i:ℝ)+1)*(π/2)=θ+r+π/2 by unfold r;ring,
    Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
  simp only [one_mul,mul_one]

theorem rotated_bound (v : Plane) (i : ℕ) (θ : ℝ) : ‖rotated v i θ‖ ≤ 2*‖v‖ := by
  rw [rotated,Complex.norm_real,Real.norm_eq_abs]
  exact intercept_bound _ _

theorem rotated_periodic (v : Plane) (i : ℕ) : Function.Periodic (rotated v i) (2*π) := by
  intro θ
  simp only [rotated,show θ+2*π+(i:ℝ)*(π/2)=θ+(i:ℝ)*(π/2)+2*π by ring,
    intercept,cos_add_two_pi,sin_add_two_pi]

theorem raw_zero (a : GeneratorData) (k : ℕ) (v : Plane) (θ : ℝ) :
    rawGrad a k 0 v θ = (intercept v θ:ℂ)*a (k+1) 0 := by simp [rawGrad,rotated]

theorem raw_basis (a : GeneratorData) (k l : ℕ) (v : Plane) (θ : ℝ) :
    rawGrad a k l v θ = v 0 • rawGrad a k l (basisVec 0) θ +
      v 1 • rawGrad a k l (basisVec 1) θ := by
  simp only [rawGrad,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [rotated,basisVec,intercept,Complex.real_smul]
  ring

theorem raw_deriv (ha : DataChain a d) (h : k+1+l < d) (v : Plane) (θ : ℝ) :
    HasDerivAt (fun t => rawGrad (a t) k l v t) (rawGrad (a θ) k (l+1) v θ) θ := by
  have hh := leibniz (r:=l) (f:=fun _ t i => rotated v i t)
    (g:=fun _ t j => a t (k+1) j)
    (fun i _ => Link.static (rotated_deriv v i))
    (fun j hj => Link.static (ha (k+1) j (by omega)))
  exact hh.eval 0 θ

theorem raw_periodic (ha : Function.Periodic a (2*π)) (k l : ℕ) (v : Plane) :
    Function.Periodic (fun t => rawGrad (a t) k l v t) (2*π) := by
  intro t
  simp only [rawGrad,ha t,rotated_periodic _ _ t]

theorem raw_norm (a : GeneratorData) (k l : ℕ) (v : Plane) (t : ℝ)
    {B : ℕ → ℝ} (h : ∀ j ≤ l, ‖a (k+1) j‖ ≤ B j) :
    ‖rawGrad a k l v t‖ ≤
      (∑ i ∈ Finset.range (l+1), (l.choose i:ℝ)*2*B (l-i)) * ‖v‖ := by
  unfold rawGrad
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (rotated_bound v i t) (by positivity))
    (h (l-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms rotated_deriv
#print axioms rotated_bound
#print axioms rotated_periodic
#print axioms raw_zero
#print axioms raw_basis
#print axioms raw_deriv
#print axioms raw_periodic
#print axioms raw_norm
end Helmholtz.P1S5Cone
end
