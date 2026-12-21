import InxTail

/-!
TeX 179–181 and 2045–2049. Even the uniform closure of the family
in Lemma 5.8 has no extra element apart from the free medium. This
implies the common 4R escape bound on its C¹ closure in particular.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Concentration Helmholtz.Concentration.Virial

theorem first_power {N s : ℝ} (hN : 1 ≤ N) (hs : 2 ≤ s) {j : ℕ} (hj : j ≤ 1) :
    N^((j:ℝ)-s) ≤ N⁻¹ := by
  have he : (j:ℝ) ≤ 1 := by exact_mod_cast hj
  exact (Real.rpow_le_rpow_of_exponent_le hN
    (by linarith : (j:ℝ)-s ≤ -1)).trans_eq (Real.rpow_neg_one _)

theorem c1_decay (b : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ i : Bool, ∀ z : Plane,
    |samples N b s i z - 1| ≤ C/(N:ℝ) ∧
    ‖fderiv ℝ (differenceFromOne (samples N b s i)) z‖ ≤ C/(N:ℝ) := by
  obtain ⟨A,hA,hjet⟩ := Angular.wave_scaled_jets 1
  refine ⟨|b| * A,by positivity,?_⟩
  intro N hN i z
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have bound (v : ℝ) (hv : |v| = |b|) (j : ℕ) (hj : j ≤ 1) :
      ‖iteratedFDeriv ℝ j (differenceFromOne (Angular.medium N (v/(N:ℝ)^s))) z‖ ≤
        |b| * A/(N:ℝ) := by
    rw [contrast_eq,div_eq_mul_inv]
    have he := hjet N hN s v j hj z
    rw [hv] at he
    exact he.trans (mul_le_mul_of_nonneg_left (first_power hn hs hj) (by positivity))
  have both (j : ℕ) (hj : j ≤ 1) :
      ‖iteratedFDeriv ℝ j (differenceFromOne (samples N b s i)) z‖ ≤ |b| * A/(N:ℝ) := by
    cases i with
    | false => exact bound b rfl j hj
    | true =>
      have h := bound (-b) (abs_neg b) j hj
      rw [neg_div] at h
      exact h
  constructor
  · simpa only [norm_iteratedFDeriv_zero,differenceFromOne,Real.norm_eq_abs] using
      both 0 (by decide)
  · simpa only [norm_iteratedFDeriv_one] using both 1 le_rfl

def UniformLimit (s b : ℝ) (n : Plane → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∃ i : Bool, ∀ z : Plane,
    |n z - samples N b s i z| < ε

theorem finite_exclusion {ι : Type*} (S : Finset ι) (m : ι → Plane → ℝ)
    (n : Plane → ℝ) (h : ∀ i ∈ S, n ≠ m i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ∃ z, ε ≤ |n z - m i z| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨ε,he,hS⟩ := ih (fun i hi ↦ h i (Finset.mem_insert.mpr (Or.inr hi)))
    have hne := h a (Finset.mem_insert_self _ _)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    have hv := abs_pos.mpr (sub_ne_zero.mpr hx)
    refine ⟨min ε |n x - m a x|,lt_min he hv,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨x,min_le_right _ _⟩
    · obtain ⟨z,hz⟩ := hS i hi
      exact ⟨z,(min_le_left _ _).trans hz⟩

theorem classify_limit {s b : ℝ} (hs : 2 ≤ s) {n : Plane → ℝ}
    (h : UniformLimit s b n) :
    n = (fun _ ↦ 1) ∨ ∃ N : ℕ, 1 ≤ N ∧ ∃ i, n = samples N b s i := by
  classical
  by_cases hn : n = (fun _ ↦ 1)
  · exact Or.inl hn
  right
  by_contra! hf
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  let d := |n z - 1|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hz)
  obtain ⟨C,hC,hb⟩ := c1_decay b hs
  obtain ⟨M,hM⟩ := exists_nat_gt (2*C/d)
  let S := (Finset.Icc 1 M) ×ˢ (Finset.univ : Finset Bool)
  obtain ⟨ε,he,he'⟩ := finite_exclusion S (fun i ↦ samples i.1 b s i.2) n
    (fun i hi ↦ hf i.1 (Finset.mem_Icc.mp (Finset.mem_product.mp hi).1).1 i.2)
  obtain ⟨N,hN,i,ha⟩ := h (min ε (d/2)) (lt_min he (half_pos hd))
  rcases le_or_gt N M with hu|hu
  · have hi : (N,i) ∈ S :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hN,hu⟩,Finset.mem_univ _⟩
    obtain ⟨x,hx⟩ := he' (N,i) hi
    exact (not_lt_of_ge hx) ((ha x).trans_le (min_le_left _ _))
  · have hmn : (M:ℝ) < (N:ℝ) := by exact_mod_cast hu
    have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
    have hbd : C/(N:ℝ) < d/2 :=
      (div_lt_iff₀ hn').mpr (by nlinarith [(div_lt_iff₀ hd).mp (hM.trans hmn)])
    have he₁ := (ha z).trans_le (min_le_right _ _)
    have he₂ := (hb N hN i z).1.trans_lt hbd
    have he₃ : d ≤ |n z - samples N b s i z| + |samples N b s i z - 1| := by
      simpa only [Real.dist_eq] using dist_triangle (n z) (samples N b s i z) (1:ℝ)
    linarith

theorem escape_on_closure (hp : AxisPlancherel) {s β ε b : ℝ} {l : ℕ}
    (hs : 2 ≤ s) (hβ : 0 < β) (hu : β ≤ 1) (he : 0 < ε)
    (hr : ∀ N : ℕ, 1 ≤ N → ∀ i, Regular l β ε s (samples N b s i))
    {n : Plane → ℝ} (h : UniformLimit s b n) :
    allLaunches n ∧ escapes n := by
  have hreg : Regular l β ε s n := by
    rcases classify_limit hs h with h|⟨N,hN,i,hi⟩
    · obtain ⟨B,hB,hf⟩ := bounded_amplitudes hp l hs hβ hu he
      rw [h]
      have hfree : signedMedium 1 0 false = fun _ ↦ 1 := by
        funext z
        simp [signedMedium,Angular.medium]
      simpa only [zero_div,hfree] using hf 0 (by simpa using hB.le) 1 le_rfl false
    · rw [hi]
      exact hr N hN i
  exact hreg.2.2.2.2

#print axioms first_power
#print axioms c1_decay
#print axioms finite_exclusion
#print axioms classify_limit
#print axioms escape_on_closure

end Helmholtz.Optimality.AngularParity.Disk.LogTail
end
