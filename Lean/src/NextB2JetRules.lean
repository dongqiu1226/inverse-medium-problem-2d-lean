import NextB2Variations

/-! Local bounds on the plane before the endpoint derivatives
are multiplied by the support cutoff. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S5Kernel (direction dir_norm)
open Helmholtz.P1S5Symbol (fourth Regular)
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
set_option maxHeartbeats 2700000

variable {s : Survey} {f g : Plane → ℝ} {φ : ℝ → ℝ} {c U R B D E : ℝ} {N : ℕ}

theorem real_composition (hc : 0 < c) (hu : c < U) (hb : 1 ≤ B)
    (hφ : ContDiffOn ℝ 4 φ (Icc c U)) :
    ∃ M, 0 ≤ M ∧ ∀ n, Regular c U B n → ∀ j ≤ 4, ∀ x : Plane,
      ‖iteratedFDeriv ℝ j (φ ∘ n.n) x‖ ≤ M := by
  have h (j : Fin 5) : ∃ M : ℝ, ∀ t ∈ Icc c U,
      ‖iteratedFDerivWithin ℝ j.val φ (Icc c U) t‖ ≤ M := by
    have hj : j.val ≤ 4 := Nat.le_of_lt_succ j.isLt
    exact isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hu))
  choose m hm using h
  let C := ∑ j : Fin 5, |m j|
  have hC : 0 ≤ C := by unfold C;positivity
  have hg (i : ℕ) (hi : i ≤ 4) (t : ℝ) (ht : t ∈ Icc c U) :
      ‖iteratedFDerivWithin ℝ i φ (Icc c U) t‖ ≤ C := by
    let j : Fin 5 := ⟨i,by omega⟩
    exact (hm j t ht).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f:=fun l => |m l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)))
  refine ⟨24*C*B^4,by positivity,?_⟩
  intro n hn j hj x
  have hf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ j) : ‖iteratedFDeriv ℝ i n.n x‖ ≤ B^i :=
    (hn.2.2 i hi (hi'.trans hj) x).trans (le_self_pow₀ hb (by omega))
  have ht : Set.range n.n ⊆ Icc c U := Set.range_subset_iff.mpr hn.2.1
  have hcomp := norm_iteratedFDeriv_comp_le' ht (uniqueDiffOn_Icc hu) hφ hn.1
    (by exact_mod_cast hj : (j:ℕ∞ω) ≤ 4) x
    (fun i hi => hg i (hi.trans hj) _ (hn.2.1 x)) hf
  have hfac : (j.factorial:ℝ) ≤ 24 := by interval_cases j <;> norm_num [Nat.factorial]
  exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC)
    (pow_le_pow_right₀ hb hj) (by positivity) (by positivity))

theorem real_fixed (hf : ContDiff ℝ 4 f) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ j ≤ 4, ∀ x ∈ closedBall (0:Plane) R,
      ‖iteratedFDeriv ℝ j (f) x‖ ≤ M := by
  have hd : ContDiff ℝ 4 (f) := hf
  have h (j : Fin 5) : ∃ M : ℝ, ∀ x ∈ closedBall (0:Plane) R,
      ‖iteratedFDeriv ℝ j.val (f) x‖ ≤ M := by
    have hj : j.val ≤ 4 := Nat.le_of_lt_succ j.isLt
    exact (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hd.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
  choose m hm using h
  refine ⟨∑ j : Fin 5, |m j|,by positivity,?_⟩
  intro i hi x hx
  let j : Fin 5 := ⟨i,by omega⟩
  exact (hm j x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun l => |m l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)))

structure Budget (s : Survey) (N : ℕ) (f : Plane → ℝ) (D : ℝ) : Prop where
  smooth : ContDiff ℝ N f
  pos : 0 ≤ D
  jets : ∀ i : ℕ, i ≤ N → ∀ x ∈ closedBall (0:Plane) (radiusMid s),
    ‖iteratedFDeriv ℝ i f x‖ ≤ D

theorem Budget.lower (h : Budget s 4 f D) : Budget s 3 f D :=
  ⟨h.smooth.of_le (by norm_num),h.pos,fun _ hi => h.jets _ (by omega)⟩

theorem Budget.derivative (h : Budget s 4 f D) (j : Fin 2) :
    Budget s 3 (fun x => fderiv ℝ f x (direction j)) D := by
  have hd : ContDiff ℝ 3 (fderiv ℝ f) := h.smooth.fderiv_right (by norm_num)
  refine ⟨hd.clm_apply contDiff_const,h.pos,?_⟩
  intro i hi x hx
  refine (norm_iteratedFDeriv_clm_apply_const (c:=direction j) (n:=i)
    (hd.contDiffAt (x:=x)) (by exact_mod_cast hi)).trans ?_
  rw [norm_iteratedFDeriv_fderiv,dir_norm,one_mul]
  exact h.jets _ (by omega) x hx

theorem Budget.add (hf : Budget s N f D) (hg : Budget s N g E) :
    Budget s N (fun x => f x+g x) (D+E) := by
  refine ⟨hf.smooth.add hg.smooth,add_nonneg hf.pos hg.pos,?_⟩
  intro i hi x hx
  have hf' : ContDiff ℝ i f := hf.smooth.of_le (by exact_mod_cast hi)
  have hg' : ContDiff ℝ i g := hg.smooth.of_le (by exact_mod_cast hi)
  change ‖iteratedFDeriv ℝ i (f+g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply hf'.contDiffAt hg'.contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hf.jets _ hi x hx) (hg.jets _ hi x hx))

theorem Budget.mul (hf : Budget s N f D) (hg : Budget s N g E) :
    Budget s N (fun x => f x*g x) (2^N*(D*E)) := by
  have hd := hf.pos
  have he := hg.pos
  refine ⟨hf.smooth.mul hg.smooth,by positivity,?_⟩
  intro j hj x hx
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (n:=j)
    (by exact_mod_cast hj)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*(D*E) := by
      apply Finset.sum_le_sum
      intro i hi
      have hu := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf.jets i (hu.trans hj) x hx) (hg.jets (j-i) ((Nat.sub_le _ _).trans hj) x hx)
          (norm_nonneg _) hd) (by positivity)
    _ = (2:ℝ)^j*(D*E) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)

theorem Budget.weaken (hf : Budget s N f D) (h : D ≤ E) : Budget s N f E :=
  ⟨hf.smooth,hf.pos.trans h,fun j hj x hx => (hf.jets _ hj x hx).trans h⟩

theorem uniform_base (s : Survey) (hc : 0 < c) (hu : c < U) (hb : 1 ≤ B) :
    ∃ D, 0 ≤ D ∧ ∀ a, Regular c U B a → Budget s 4 (base a) D := by
  have hφ : ContDiffOn ℝ 4 (fun t => (rootValue t)^2/(4*π)) (Icc c U) := by
    simp_rw [div_eq_mul_inv]
    exact ((value_smooth hc).pow 2).mul contDiffOn_const
  obtain ⟨D,hd,h⟩ := real_composition hc hu hb hφ
  refine ⟨D,hd,?_⟩
  intro a ha
  have hd' : ContDiff ℝ 4 (fourth a) :=
    (ha.1.sqrt (fun y => (a.pos y).ne')).sqrt
      (fun y => (Real.sqrt_pos.mpr (a.pos y)).ne')
  refine ⟨?_,hd,fun i hi x _ => h a ha i hi x⟩
  unfold base
  simp_rw [div_eq_mul_inv]
  exact (hd'.pow 2).mul contDiff_const

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
