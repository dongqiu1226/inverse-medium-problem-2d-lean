import InxScales

/-!
A symbol space with unbounded derivative orders and arbitrary base
points. Constants and thresholds are uniform in the point, the entire
frequency band and any extra parameters represented in the index I.
-/
noncomputable section
open Set Finset

namespace Helmholtz.Instability.OffAxis

abbrev Family (S : Type*) := ℕ → ℝ → S

structure Jets (S I : Type*) [AddCommGroup S] [Module ℝ S] where
  tier : I → ℕ
  eta : I → ℝ
  value : I → ℕ → S →ₗ[ℝ] ℂ

variable {S I : Type*} [AddCommGroup S] [Module ℝ S] {p : Jets S I}

def Grade (p : Jets S I) (J l s : ℕ) (u : Family S) : Prop :=
  ∀ t : ℕ, ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ N : ℕ, M ≤ N → 1 ≤ N →
    ∀ k : ℝ, Band J N k → ∀ i : I, p.tier i ≤ t → ∀ j : ℕ, j ≤ t →
      ‖p.value i j (u N k)‖ ≤ C * cost l s N k

def Negligible (p : Jets S I) (J : ℕ) (u : Family S) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ t : ℕ, ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ N : ℕ,
    M ≤ N → 1 ≤ N → ∀ k : ℝ, Band J N k → ∀ i : I, p.tier i ≤ t →
    ∀ j : ℕ, j ≤ t → ‖p.value i j (u N k)‖ ≤ C*k^(-A)

variable {J l s : ℕ} {u v : Family S}

theorem grade_zero (p : Jets S I) (J l s : ℕ) : Grade p J l s 0 := by
  intro t
  exact ⟨0,0,le_rfl,by simp⟩

theorem Grade.weaken (h : Grade p J l s u) {r : ℕ} (hr : r ≤ s) : Grade p J l r u := by
  intro t
  obtain ⟨C,M,hC,hM⟩ := h t
  refine ⟨C,M,hC,?_⟩
  intro N hN hn k hk i hi j hj
  exact (hM N hN hn k hk i hi j hj).trans
    (mul_le_mul_of_nonneg_left (cost_antitone hn hk l hr) hC)

theorem Grade.add (hu : Grade p J l s u) (hv : Grade p J l s v) :
    Grade p J l s (u+v) := by
  intro t
  obtain ⟨C,M,hC,hM⟩ := hu t
  obtain ⟨D,L,hD,hL⟩ := hv t
  refine ⟨C+D,max M L,add_nonneg hC hD,?_⟩
  intro N hN hn k hk i hi j hj
  rw [Pi.add_apply,Pi.add_apply,map_add,add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (hM N ((le_max_left _ _).trans hN) hn k hk i hi j hj)
      (hL N ((le_max_right _ _).trans hN) hn k hk i hi j hj))

theorem Grade.neg (hu : Grade p J l s u) : Grade p J l s (-u) := by
  intro t
  obtain ⟨C,M,hC,hM⟩ := hu t
  refine ⟨C,M,hC,?_⟩
  intro N hN hn k hk i hi j hj
  rw [Pi.neg_apply,Pi.neg_apply,map_neg,norm_neg]
  exact hM N hN hn k hk i hi j hj

theorem Grade.sub (hu : Grade p J l s u) (hv : Grade p J l s v) :
    Grade p J l s (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem grade_finite {T : Finset ℕ} {F : ℕ → Family S}
    (h : ∀ i ∈ T, Grade p J l s (F i)) : Grade p J l s (∑ i ∈ T, F i) := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty]; exact grade_zero _ _ _ _
  | @insert i T hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add
      (ih (fun j hj ↦ h j (mem_insert.mpr (Or.inr hj))))

theorem grade_rapid (h : ∀ n : ℕ, Grade p J l n u) : Negligible p J u := by
  intro A hA t
  obtain ⟨s,hs⟩ := exists_nat_gt ((J:ℝ)*(A+l))
  obtain ⟨C,M,hC,he⟩ := h s t
  refine ⟨C,M,hC,?_⟩
  intro N hN hn k hk i hi j hj
  exact (he N hN hn k hk i hi j hj).trans
    (mul_le_mul_of_nonneg_left (finite_order hn hk hA.le hs.le) hC)

def «prefix» (f : ℕ → Family S) (n : ℕ) := ∑ i ∈ range n, f i

theorem prefix_diff (f : ℕ → Family S) {n m : ℕ} (h : n ≤ m) :
    «prefix» f m - «prefix» f n = ∑ i ∈ Ico n m, f i := by
  unfold «prefix»
  exact sub_eq_iff_eq_add'.mpr (sum_range_add_sum_Ico f h).symm

#print axioms grade_zero
#print axioms Grade.weaken
#print axioms Grade.add
#print axioms Grade.neg
#print axioms Grade.sub
#print axioms grade_finite
#print axioms grade_rapid
#print axioms prefix_diff

end Helmholtz.Instability.OffAxis
end
