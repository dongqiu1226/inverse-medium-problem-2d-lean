import Helmholtz.P1S5BoundsAt

/-!
Class C, Lemma 5.5, source/main.tex 1640–1659.
Two-jet estimates for Banach-valued bilinear expressions and local
uniformity of jets near zero. No compactness of a Banach ball is used.
-/
noncomputable section
namespace Helmholtz.WFB1.Jacobi
open Helmholtz.P1S5Polar Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1000000

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {x : D} {a b : ℝ}

theorem bounded_bilinear (L : E →L[ℝ] F →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    {f : D → E} {g : D → F} (hf : Bounded a f x) (hg : Bounded b g x) :
    Bounded (4*a*b) (fun y ↦ L (f y) (g y)) x := by
  obtain ⟨U,hU,hu,hf'⟩ := local_open hf.1
  obtain ⟨V,hV,hv,hg'⟩ := local_open hg.1
  have ho := hU.inter hV
  have hx : x ∈ U ∩ V := ⟨hu,hv⟩
  refine ⟨(L.contDiff.contDiffAt.comp x hf.1).clm_apply hg.1,?_⟩
  intro n hn
  rw [← iteratedFDerivWithin_of_isOpen n ho hx]
  refine (L.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hf'.mono inter_subset_left) (hg'.mono inter_subset_right) ho.uniqueDiffOn hx
    (by exact_mod_cast hn : (n:ℕ∞ω) ≤ 2) hL).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*a*b := by
      apply Finset.sum_le_sum
      intro i hi
      replace hi := Finset.mem_range.mp hi
      rw [iteratedFDerivWithin_of_isOpen i ho hx,iteratedFDerivWithin_of_isOpen (n-i) ho hx]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 _ (by omega)) (by positivity))
        (hg.2 _ (by omega)) (norm_nonneg _) (mul_nonneg (by positivity) hf.pos)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by interval_cases n <;> norm_num) hf.pos) hg.pos

theorem bounded_scale {f : D → ℝ} {g : D → E}
    (hf : Bounded a f x) (hg : Bounded b g x) :
    Bounded (4*a*b) (fun y ↦ f y • g y) x :=
  bounded_bilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    ContinuousLinearMap.opNorm_lsmul_le hf hg

theorem near_zero_bound {f : D → E} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : D, ‖x‖ < δ → Bounded C f x := by
  let q := fun i : ℕ ↦ ‖iteratedFDeriv ℝ i f 0‖ + 1
  have hq (i : ℕ) (hi : i ≤ 2) :
      ∀ᶠ x in 𝓝 (0 : D), ‖iteratedFDeriv ℝ i f x‖ < q i :=
    (hf.continuousAt_iteratedFDeriv (by exact_mod_cast hi)).norm.tendsto.eventually
      (gt_mem_nhds (show ‖iteratedFDeriv ℝ i f 0‖ < q i by unfold q; linarith))
  obtain ⟨U,hU,hu,hf'⟩ := local_open hf
  let C := max (q 0) (max (q 1) (q 2))
  have he : ∀ᶠ x in 𝓝 (0 : D), Bounded C f x := by
    filter_upwards [hU.mem_nhds hu,hq 0 (by decide),hq 1 (by decide),hq 2 le_rfl]
      with x hx h₀ h₁ h₂
    refine ⟨hf'.contDiffAt (hU.mem_nhds hx),?_⟩
    intro i hi
    interval_cases i
    · exact h₀.le.trans (le_max_left _ _)
    · exact h₁.le.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact h₂.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨δ,C,hδ,he.self_of_nhds.pos,fun x hx ↦ hb (mem_ball_zero_iff.mpr hx)⟩

#print axioms bounded_bilinear
#print axioms bounded_scale
#print axioms near_zero_bound
end Helmholtz.WFB1.Jacobi
end
