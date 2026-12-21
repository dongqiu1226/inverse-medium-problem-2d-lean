import Helmholtz.P1S6MotionLeft

/-! Section 6. Accumulation of true phase factors across a finite chain of patches. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def Agrees {ι : Type*} (k : ι → ℝ) (u v : ι → ℂ) :=
  Rapid k (fun i => ‖u i - v i‖)

variable {ι : Type*} {k : ι → ℝ} {u v z a : ι → ℂ}

theorem Agrees.refl (k : ι → ℝ) (u : ι → ℂ) : Agrees k u u := by
  intro n
  simpa using Growth.constant k (le_refl (0:ℝ))

theorem Agrees.symm (hu : Agrees k u v) : Agrees k v u := by
  unfold Agrees
  simp_rw [norm_sub_rev (v _) (u _)]
  exact hu

theorem Agrees.trans (hu : Agrees k u v) (hk : ∀ i, 1 ≤ k i) (hv : Agrees k v z) :
    Agrees k u z := by
  unfold Agrees at *
  refine (hu.add hv).mono hk (fun _ => norm_nonneg _) (fun i => ?_)
  simpa only [sub_add_sub_cancel] using norm_add_le (u i - v i) (v i - z i)

theorem Agrees.unit_mul (hu : Agrees k u v) (ha : ∀ i, ‖a i‖ = 1) :
    Agrees k (fun i => a i * u i) (fun i => a i * v i) := by
  unfold Agrees
  simp_rw [← mul_sub,norm_mul,ha,one_mul]
  exact hu

theorem Agrees.mul (hu : Agrees k u v) {d : ℕ} (ha : Growth k d (fun i => ‖a i‖)) :
    Agrees k (fun i => a i * u i) (fun i => a i * v i) := by
  unfold Agrees at *
  simp_rw [← mul_sub,norm_mul,mul_comm ‖a _‖]
  exact hu.mul ha

theorem Agrees.reverse (ha : ∀ i, ‖a i‖ = 1)
    (hu : Agrees k u (fun i => a i * v i)) :
    Agrees k v (fun i => (a i)⁻¹ * u i) := by
  have hn (i) : a i ≠ 0 := fun h => by simpa [h] using ha i
  have hi (i) : ‖(a i)⁻¹‖ = 1 := by rw [norm_inv,ha,inv_one]
  have hh := hu.symm.unit_mul hi
  simpa only [inv_mul_cancel_left₀ (hn _)] using hh

theorem Agrees.chain (hk : ∀ i, 1 ≤ k i) (ha : ∀ i, ‖a i‖ = 1)
    (w : ℕ → ι → ℂ) (m n : ℕ)
    (hs : ∀ j, m ≤ j → j < m+n → Agrees k (w (j+1)) (fun i => a i * w j i)) :
    Agrees k (w (m+n)) (fun i => (a i)^n * w m i) := by
  induction n with
  | zero => simpa using Agrees.refl k (w m)
  | succ n ih =>
    have h := ih (fun j hj hj' => hs j hj (by omega))
    have hh := (hs (m+n) (by omega) (by omega)).trans hk (h.unit_mul ha)
    simpa only [pow_succ',mul_assoc,Nat.add_succ] using hh

#print axioms Agrees.refl
#print axioms Agrees.symm
#print axioms Agrees.trans
#print axioms Agrees.unit_mul
#print axioms Agrees.mul
#print axioms Agrees.reverse
#print axioms Agrees.chain
end Helmholtz.Instability.P1Strip
