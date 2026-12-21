import Helmholtz.P1Modes

/-! Section 6, lines 2365–2378, C. Synthesis of the full conjugating
operator and its exact defect from the nonzero mode equations. -/
noncomputable section
open Finset
namespace Helmholtz.Instability.P1Off
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (P : Op X) (Q : X →L[ℝ] X) (p q : Op X) (solve : ℤ → Op X → Op X)

def band (j : ℕ) := Finset.Icc (-(j:ℤ)) j

def combo (k : ℕ) : Op X := ∑ a ∈ band k, mode p q solve k a

theorem combo_zero (x : X) : combo p q solve 0 x = x := by
  simp [combo,band,initial]

theorem combo_apply (k : ℕ) (x : X) :
    combo p q solve k x = ∑ a ∈ band k, mode p q solve k a x := by
  rw [combo,LinearMap.sum_apply]

theorem padded (hs : ∀ a, solve a 0 = 0) {k j : ℕ} (hkj : k ≤ j) (x : X) :
    (∑ a ∈ band j, mode p q solve k a x) = combo p q solve k x := by
  rw [combo_apply]
  symm
  refine sum_subset ?_ ?_
  · intro a ha
    simp only [band,mem_Icc] at *
    omega
  intro a _ ha
  rw [(support_rows p q solve hs k).1 a ?_]
  · rfl
  simp only [band,mem_Icc,valid] at *
  omega

theorem shifted_sum (hs : ∀ a, solve a 0 = 0) (k : ℕ) (x : X) (d : ℤ)
    (hd : -1 ≤ d ∧ d ≤ 1) :
    (∑ a ∈ band (k+1), mode p q solve k (a+d) x) = combo p q solve k x := by
  let f := fun a : ℤ => a+d
  have h : Set.InjOn f (band (k+1)) := fun _ _ _ _ e => add_right_cancel e
  rw [← sum_image (s := band (k+1)) (g := f) (f := fun a => mode p q solve k a x) h,combo_apply]
  symm
  refine sum_subset ?_ ?_
  · intro a ha
    refine mem_image.mpr ⟨a-d,?_,by simp [f]⟩
    simp only [band,mem_Icc] at *
    omega
  intro a _ ha
  rw [(support_rows p q solve hs k).1 a ?_]
  · rfl
  simp only [band,mem_Icc,valid] at *
  omega

theorem sum_rhs (hs : ∀ a, solve a 0 = 0) (hQ : ∀ x, Q x = p x + q x)
    (k : ℕ) (x : X) :
    (∑ a ∈ band (k+1), rhs p q solve k a x) =
      Q (combo p q solve k x) -
        ∑ i ∈ range k, combo p q solve (i+1) (effective p q solve (k-1-i) x) := by
  simp only [rhs,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.sum_apply,sum_sub_distrib,sum_add_distrib]
  rw [← map_sum,← map_sum,hQ]
  simp_rw [sub_eq_add_neg (a := (_:ℤ))]
  rw [shifted_sum p q solve hs k x (-1) (by omega),
    shifted_sum p q solve hs k x 1 (by omega),sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact padded p q solve hs (by have := mem_range.mp hi; omega) _

/-- All nonzero modes use the same commutator solver. The zero mode
is subtracted into the effective potential without any division. -/
def modal_error (k : ℕ) (a : ℤ) (x : X) :=
  if a = 0 then 0 else
    let B := solve a (rhs p q solve k a)
    P (B x) - B (P x) - rhs p q solve k a x

theorem modal_eq (k : ℕ) (a : ℤ) (x : X) :
    modal_error P p q solve k a x =
      P (mode p q solve (k+1) a x) - mode p q solve (k+1) a (P x) -
        rhs p q solve k a x + (if a=0 then effective p q solve k x else 0) := by
  by_cases h : a=0
  · simp [h,modal_error,mode_update,zero_mode]
  simp [h,modal_error,mode_update]

theorem defect_sum (hs : ∀ a, solve a 0 = 0) (hQ : ∀ x, Q x = p x + q x)
    (k : ℕ) (x : X) :
    defect P Q (combo p q solve) (effective p q solve) k x =
      ∑ a ∈ band (k+1), modal_error P p q solve k a x := by
  simp_rw [modal_eq]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← map_sum,
    ← combo_apply,← combo_apply,sum_rhs Q p q solve hs hQ]
  have hz : (0:ℤ) ∈ band (k+1) := by simp only [band,mem_Icc]; omega
  rw [sum_ite_eq',if_pos hz,defect,sum_range_succ',combo_zero,Nat.sub_zero]
  simp_rw [show ∀ i, k-1-i = k - (i+1) by intro i; omega]
  abel

#print axioms combo_zero
#print axioms combo_apply
#print axioms padded
#print axioms shifted_sum
#print axioms sum_rhs
#print axioms modal_eq
#print axioms defect_sum
end Helmholtz.Instability.P1Off
