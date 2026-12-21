import ScBoxChains

/-!
Lemma 4.2, lines 880–889. Explicit polygonal interpolants of
the box chains on the normalized time interval. There is no
assumption of a Lipschitz Hamilton field. The uniform Lipschitz
bound below is for paths, not for the vector field.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def grid (L j : ℕ) := (j:ℝ) / (L:ℝ)
def ramp (L j : ℕ) (t : ℝ) := min 1 (max 0 ((L:ℝ)*t - j))

def polygon (L : ℕ) (z : ℕ → V) (t : ℝ) :=
  z 0 + ∑ j ∈ Finset.range L, ramp L j t • (z (j+1) - z j)

variable {L j n : ℕ} {s t : ℝ}

theorem grid_zero (L : ℕ) : grid L 0 = 0 := by simp [grid]
theorem grid_last (hl : 0 < L) : grid L L = 1 := by
  rw [grid,div_self (by positivity)]
theorem grid_order (L : ℕ) (h : j ≤ n) : grid L j ≤ grid L n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
theorem grid_unit (hl : 0 < L) (h : j ≤ L) : grid L j ∈ Icc (0:ℝ) 1 :=
  ⟨(grid_zero L).symm.le.trans (grid_order L (Nat.zero_le _)),
    (grid_order L h).trans_eq (grid_last hl)⟩

theorem grid_exists (hl : 0 < L) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ j < L, t ∈ Icc (grid L j) (grid L (j+1)) := by
  have cover (n : ℕ) (h : 0 < n) (hu : t ≤ grid L n) :
      ∃ j < n, t ∈ Icc (grid L j) (grid L (j+1)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hx : grid L n ≤ t
      · exact ⟨n,Nat.lt_succ_self n,hx,hu⟩
      have hn : 0 < n := by
        by_contra! hn
        have : n = 0 := by omega
        rw [this,grid_zero] at hx
        exact hx ht.1
      obtain ⟨j,hj,hj'⟩ := ih hn (le_of_not_ge hx)
      exact ⟨j,by omega,hj'⟩
  exact cover L hl (ht.2.trans_eq (grid_last hl).symm)

theorem ramp_low (hl : 0 < L) (ht : t ≤ grid L j) : ramp L j t = 0 := by
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < L)).mp ht
  rw [ramp,max_eq_left (by nlinarith),min_eq_right zero_le_one]

theorem ramp_high (hl : 0 < L) (ht : grid L (j+1) ≤ t) : ramp L j t = 1 := by
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < L)).mp ht
  push_cast at h
  rw [ramp,min_eq_left (le_max_of_le_right (by nlinarith))]

theorem ramp_center (hl : 0 < L) (ht : t ∈ Icc (grid L j) (grid L (j+1))) :
    ramp L j t = (L:ℝ)*(t-grid L j) := by
  have h₁ := (div_le_iff₀ (by positivity : (0:ℝ) < L)).mp ht.1
  have h₂ := (le_div_iff₀ (by positivity : (0:ℝ) < L)).mp ht.2
  push_cast at h₂
  rw [ramp,max_eq_right (by nlinarith),min_eq_right (by nlinarith),grid]
  have h : (L:ℝ) ≠ 0 := by positivity
  field_simp

theorem polygon_node (hl : 0 < L) (z : ℕ → V) (hj : j ≤ L) :
    polygon L z (grid L j) = z j := by
  have low (i : ℕ) (hi : i < j) : ramp L i (grid L j) = 1 :=
    ramp_high hl (grid_order L hi)
  have high (i : ℕ) (hi : j ≤ i) : ramp L i (grid L j) = 0 :=
    ramp_low hl (grid_order L hi)
  have aux (n : ℕ) (hn : j ≤ n) :
      ∑ i ∈ Finset.range n, ramp L i (grid L j) • (z (i+1)-z i) = z j - z 0 := by
    induction n, hn using Nat.le_induction with
    | base =>
      refine (Finset.sum_congr rfl ?_).trans (Finset.sum_range_sub z j)
      intro i hi
      rw [low i (Finset.mem_range.mp hi),one_smul]
    | succ n hn ih =>
      rw [Finset.sum_range_succ,ih,high _ hn,zero_smul,add_zero]
  rw [polygon,aux _ hj]
  abel


theorem polygon_cell (hl : 0 < L) (z : ℕ → V) (hj : j < L)
    (ht : t ∈ Icc (grid L j) (grid L (j+1))) :
    polygon L z t = z j + ((L:ℝ)*(t-grid L j)) • (z (j+1) - z j) := by
  have he : polygon L z t - polygon L z (grid L j) =
      ((L:ℝ)*(t-grid L j)) • (z (j+1) - z j) := by
    rw [polygon,polygon,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · rw [ramp_center hl ht,ramp_low hl (le_refl _),zero_smul,sub_zero]
    · intro i _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · have he := grid_order L (show i+1 ≤ j from h)
        rw [ramp_high hl (he.trans ht.1),ramp_high hl he,sub_self]
      · have he := grid_order L (show j+1 ≤ i from h)
        rw [ramp_low hl (ht.2.trans he),ramp_low hl (grid_order L h.le),sub_self]
  rw [polygon_node hl z hj.le] at he
  rw [← he]
  abel

theorem ramp_sum (hl : 0 < L) (ht : t ∈ Icc (0:ℝ) 1) :
    ∑ i ∈ Finset.range L, ramp L i t = (L:ℝ)*t := by
  obtain ⟨j,hj,hc⟩ := grid_exists hl ht
  have h := polygon_cell hl (fun i ↦ (i:ℝ)) hj hc
  simp only [polygon,Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_left,smul_eq_mul,mul_one] at h
  rw [h,grid]
  have hp : (L:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem polygon_continuous (L : ℕ) (z : ℕ → V) : Continuous (polygon L z) := by
  unfold polygon ramp
  fun_prop

theorem polygon_lip (hl : 0 < L) {z : ℕ → V} {D : ℝ}
    (hb : ∀ i < L, ‖z (i+1)-z i‖ ≤ D) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    ‖polygon L z t - polygon L z s‖ ≤ ((L:ℝ)*D)*(t-s) := by
  rw [polygon,polygon,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range L, (ramp L i t - ramp L i s)*D := by
      apply Finset.sum_le_sum
      intro i hi
      have h : ramp L i s ≤ ramp L i t := by
        unfold ramp
        exact min_le_min le_rfl (max_le_max le_rfl
          (sub_le_sub (mul_le_mul_of_nonneg_left hst (by positivity)) le_rfl))
      rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
      exact mul_le_mul_of_nonneg_left (hb i (Finset.mem_range.mp hi)) (sub_nonneg.mpr h)
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_sub_distrib,ramp_sum hl ht,ramp_sum hl hs]
      ring

theorem cell_right (hl : 0 < L) {z : ℕ → V} {D : ℝ}
    (hb : ∀ i < L, ‖z (i+1)-z i‖ ≤ D) (hj : j < L)
    (ht : t ∈ Icc (grid L j) (grid L (j+1))) :
    ‖polygon L z t-z (j+1)‖ ≤ D := by
  have h₁ := grid_unit hl hj.le
  have h₂ := grid_unit hl (show j+1 ≤ L from hj)
  have h₃ : t ∈ Icc (0:ℝ) 1 := ⟨h₁.1.trans ht.1,ht.2.trans h₂.2⟩
  have h := polygon_lip hl hb h₃ h₂ ht.2
  rw [polygon_node hl z hj] at h
  rw [norm_sub_rev]
  have hD := (norm_nonneg _).trans (hb j hj)
  refine h.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 _)
    (by positivity : 0 ≤ (L:ℝ)*D)).trans_eq ?_)
  unfold grid
  push_cast
  have hp : (L:ℝ) ≠ 0 := by positivity
  field_simp
  ring

#print axioms grid_zero
#print axioms grid_last
#print axioms grid_order
#print axioms grid_unit
#print axioms grid_exists
#print axioms ramp_low
#print axioms ramp_high
#print axioms ramp_center
#print axioms polygon_node
#print axioms polygon_cell
#print axioms ramp_sum
#print axioms polygon_continuous
#print axioms polygon_lip
#print axioms cell_right

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
