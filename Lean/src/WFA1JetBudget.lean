import Helmholtz.Interfaces

/-! Lemma 4.2. Finite spatial derivative bounds for localized wave amplitudes.
R denotes the spatial differentiation cost, typically h^(-39/40). -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff
namespace Helmholtz.WFA1

def direction (v : Plane) (f : Plane → ℂ) (y : Plane) := fderiv ℝ f y v

structure Budget (N : ℕ) (R A : ℝ) (f : Plane → ℂ) (x : Plane) : Prop where
  smooth : ContDiff ℝ ∞ f
  cost : 0 ≤ R
  bound : 0 ≤ A
  jets : ∀ j ≤ N, ‖iteratedFDeriv ℝ j f x‖ ≤ A * R^j

namespace Budget

variable {N M : ℕ} {R A B : ℝ} {f g : Plane → ℂ} {x : Plane}

theorem at_order (h : Budget N R A f x) (i : ℕ) : ContDiffAt ℝ i f x :=
  (h.smooth.of_le (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).contDiffAt

theorem value (h : Budget N R A f x) : ‖f x‖ ≤ A := by
  simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using h.jets 0 (Nat.zero_le _)

theorem adjust (h : Budget N R A f x) (hm : M ≤ N) (ha : A ≤ B) : Budget M R B f x :=
  ⟨h.smooth,h.cost,h.bound.trans ha,fun j hj => (h.jets j (hj.trans hm)).trans
    (mul_le_mul_of_nonneg_right ha (pow_nonneg h.cost _))⟩

theorem add (hf : Budget N R A f x) (hg : Budget N R B g x) :
    Budget N R (A+B) (f+g) x := by
  refine ⟨hf.smooth.add hg.smooth,hf.cost,add_nonneg hf.bound hg.bound,?_⟩
  intro j hj
  rw [iteratedFDeriv_add_apply (hf.at_order j) (hg.at_order j),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.jets j hj) (hg.jets j hj))

theorem scale (hf : Budget N R A f x) (c : ℂ) : Budget N R (‖c‖*A) (c • f) x := by
  refine ⟨hf.smooth.const_smul c,hf.cost,mul_nonneg (norm_nonneg _) hf.bound,?_⟩
  intro j hj
  rw [iteratedFDeriv_const_smul_apply (hf.at_order j),norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.jets _ hj) (norm_nonneg _)

theorem product (hf : Budget N R A f x) (hg : Budget N R B g x) :
    Budget N R (2^N*(A*B)) (f*g) x := by
  have hR := hf.cost
  have hA := hf.bound
  have hB := hg.bound
  refine ⟨hf.smooth.mul hg.smooth,hR,by positivity,?_⟩
  intro j hj
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (n:=j)
    (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (A*B*R^j) := by
      apply Finset.sum_le_sum
      intro i hi
      have hu := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hf.jets i (hu.trans hj)) (by positivity))
        (hg.jets (j-i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show R^j = R^i*R^(j-i) by rw [← pow_add,Nat.add_sub_of_le hu]]
      ring
    _ = (2:ℝ)^j * (A*B*R^j) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := by
      rw [mul_assoc (2^N)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)

theorem diff (hf : Budget (N+1) R A f x) (v : Plane) :
    Budget N R (‖v‖ * A * R) (direction v f) x := by
  have hR := hf.cost
  have hA := hf.bound
  have hd := hf.smooth.fderiv_right (m:=∞) (by simp)
  refine ⟨hd.clm_apply contDiff_const,hR,by positivity,?_⟩
  intro j hj
  refine (norm_iteratedFDeriv_clm_apply_const (c:=v) (n:=j) (hd.contDiffAt (x:=x))
    (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  refine (mul_le_mul_of_nonneg_left (hf.jets _ (Nat.succ_le_succ hj)) (norm_nonneg _)).trans_eq ?_
  rw [pow_succ]
  ring

#print axioms at_order
#print axioms value
#print axioms adjust
#print axioms add
#print axioms scale
#print axioms product
#print axioms diff
end Budget
end Helmholtz.WFA1
end
