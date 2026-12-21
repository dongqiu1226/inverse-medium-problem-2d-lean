import Mathlib

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
Local versions of the composition and product estimates. Open sets
are selected after the base point, so no uniform radius is assumed.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1400000

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} {C B : ℝ} {n : ℕ}

def Bounded (C : ℝ) (f : E → F) (x : E) :=
  ContDiffAt ℝ 2 f x ∧ ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f x‖ ≤ C

theorem local_open (hf : ContDiffAt ℝ 2 f x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 f U := by
  obtain ⟨U,hU,hu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V,hv,hV,hx⟩ := mem_nhds_iff.mp hU
  exact ⟨V,hV,hx,hu.mono hv⟩

theorem local_comp (hg : Bounded C g (f x)) (hf : ContDiffAt ℝ 2 f x) (hn : n ≤ 2)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B^i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (n.factorial:ℝ)*C*B^n := by
  obtain ⟨V,hV,hv,hg'⟩ := local_open hg.1
  obtain ⟨U,hU,hu,hf'⟩ := local_open hf
  obtain ⟨W,hw,hW,hx⟩ := mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hv))
  have ha := hU.inter hW
  have hd : x ∈ U ∩ W := ⟨hu,hx⟩
  have hm : MapsTo f (U ∩ W) V := fun _ hz => hw hz.2
  rw [← iteratedFDerivWithin_of_isOpen n ha hd]
  apply norm_iteratedFDerivWithin_comp_le hg' (hf'.mono inter_subset_left)
    (by exact_mod_cast hn) hV.uniqueDiffOn ha.uniqueDiffOn hm hd
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hV hv]
    exact hg.2 i (hi.trans hn)
  intro i hi hj
  rw [iteratedFDerivWithin_of_isOpen i ha hd]
  exact hb i hi hj

theorem Bounded.pos (hf : Bounded C f x) : 0 ≤ C :=
  (norm_nonneg _).trans (hf.2 0 (by decide))

theorem Bounded.value (hf : Bounded C f x) : ‖f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using hf.2 0 (by decide)

theorem Bounded.first (hf : Bounded C f x) : ‖fderiv ℝ f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_one] using hf.2 1 (by decide)

theorem Bounded.second (hf : Bounded C f x) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C := by
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact hf.2 2 le_rfl

theorem Bounded.comp (hg : Bounded C g (f x)) (hf : Bounded B f x) :
    Bounded (2*C*(B+1)^2) (g ∘ f) x := by
  have hp := hf.pos
  have hc := hg.pos
  refine ⟨hg.1.comp x hf.1,?_⟩
  intro n hn
  have hd : 1 ≤ B+1 := by linarith
  refine (local_comp (B:=B+1) hg hf.1 hn ?_).trans ?_
  · intro i hi hj
    exact (hf.2 i (hj.trans hn)).trans ((show B ≤ (B+1)^1 by simp).trans
      (pow_le_pow_right₀ hd hi))
  have he : (n.factorial:ℝ) ≤ 2 := by interval_cases n <;> norm_num [Nat.factorial]
  exact mul_le_mul (mul_le_mul_of_nonneg_right he hc) (pow_le_pow_right₀ hd hn)
    (by positivity) (by positivity)

theorem Bounded.mul {f g : E → ℝ} (hf : Bounded C f x) (hg : Bounded B g x) :
    Bounded (4*C*B) (fun y => f y*g y) x := by
  obtain ⟨U,hU,hu,hf'⟩ := local_open hf.1
  obtain ⟨V,hV,hv,hg'⟩ := local_open hg.1
  have ha := hU.inter hV
  have hx : x ∈ U ∩ V := ⟨hu,hv⟩
  refine ⟨hf.1.mul hg.1,?_⟩
  intro n hn
  rw [← iteratedFDerivWithin_of_isOpen n ha hx]
  refine (norm_iteratedFDerivWithin_mul_le (hf'.mono inter_subset_left)
    (hg'.mono inter_subset_right) ha.uniqueDiffOn hx (by exact_mod_cast hn : (n:ℕ∞ω) ≤ 2)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*C*B := by
      apply Finset.sum_le_sum
      intro i hi
      replace hi := Finset.mem_range.mp hi
      rw [iteratedFDerivWithin_of_isOpen i ha hx,iteratedFDerivWithin_of_isOpen (n-i) ha hx]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 _ (by omega)) (by positivity))
        (hg.2 _ (by omega)) (norm_nonneg _) (mul_nonneg (by positivity) hf.pos)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by interval_cases n <;> norm_num) hf.pos) hg.pos

#print axioms local_open
#print axioms local_comp
#print axioms Bounded.pos
#print axioms Bounded.value
#print axioms Bounded.first
#print axioms Bounded.second
#print axioms Bounded.comp
#print axioms Bounded.mul
end Helmholtz.P1S5Polar
end
