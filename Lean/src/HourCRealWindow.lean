import InxQuotient

/-!
Section 6, equation (elim). Continuous frequencies, with an arbitrary
additional index (in the disk problem this index is a pair of angles).
All constants and lower thresholds below are independent of that index.
-/
noncomputable section
open Finset
open scoped ContDiff
namespace Helmholtz.Instability.RealWindow
open OffAxis

structure Point (J : ℕ) (Y : Type) where
  N : ℝ
  k : ℝ
  aux : Y
  large : 1 ≤ N
  lo : N^2 ≤ k
  hi : k ≤ N^J

variable {J : ℕ} {Y : Type}
variable {S I : Type*} [AddCommGroup S] [Module ℝ S] {p : Jets S I}
variable {c R : ℝ} {a : ℤ} {l s : ℕ}

theorem Point.pos (w : Point J Y) : 0 < w.N := zero_lt_one.trans_le w.large
theorem Point.mid (w : Point J Y) : w.N ≤ w.k :=
  (by nlinarith [w.large] : w.N ≤ w.N^2).trans w.lo
theorem Point.kpos (w : Point J Y) : 0 < w.k := w.pos.trans_le w.mid

def Point.μ (w : Point J Y) := w.N / w.k

theorem Point.shift (w : Point J Y) :
    0 < w.μ ∧ w.μ ≤ w.N⁻¹ ∧ w.μ⁻¹ ≤ w.N^J ∧ w.k⁻¹ / w.μ = w.N⁻¹ := by
  have hn := w.pos
  have hk := w.kpos
  unfold Point.μ
  refine ⟨by positivity,?_,?_,by field_simp⟩
  · rw [← one_div,div_le_div_iff₀ hk hn,one_mul,← pow_two]
    exact w.lo
  · rw [inv_div]
    exact (div_le_self hk.le w.large).trans w.hi

def Large (P : Point J Y → Prop) : Prop := ∃ T : ℝ, ∀ w : Point J Y, T ≤ w.N → P w

theorem Large.and {P Q : Point J Y → Prop} (hp : Large P) (hq : Large Q) :
    Large (fun w => P w ∧ Q w) := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨r,hr⟩ := hq
  exact ⟨max t r,fun w h => ⟨ht w ((le_max_left _ _).trans h),hr w ((le_max_right _ _).trans h)⟩⟩

theorem Large.mono {P Q : Point J Y → Prop} (hp : Large P) (h : ∀ w, P w → Q w) :
    Large Q := by
  obtain ⟨t,ht⟩ := hp
  exact ⟨t,fun w hw => h w (ht w hw)⟩

theorem large_all {ι : Type*} (b : Finset ι) {P : ι → Point J Y → Prop}
    (h : ∀ i ∈ b, Large (P i)) : Large (fun w => ∀ i ∈ b, P i w) := by
  classical
  induction b using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i b hi ih =>
    have he := (h i (mem_insert_self _ _)).and (ih (fun j hj => h j (mem_insert_of_mem hj)))
    refine he.mono ?_
    intro w hw j hj
    rcases mem_insert.mp hj with rfl | hh
    · exact hw.1
    exact hw.2 _ hh

def weight (l s : ℕ) (w : Point J Y) := w.N^l / w.N^s

theorem weight_pos (l s : ℕ) (w : Point J Y) : 0 < weight l s w := by
  have := w.pos
  unfold weight
  positivity

def Size (p : Jets S I) (l s : ℕ) (f : Point J Y → S) : Prop :=
  ∀ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ Large fun w =>
    ∀ i, p.tier i ≤ t → ∀ j ≤ t, ‖p.value i j (f w)‖ ≤ C * weight l s w

variable {f g : Point J Y → S}

theorem size_zero (p : Jets S I) (l s : ℕ) : Size p l s (fun _ : Point J Y => 0) := by
  intro t
  exact ⟨0,le_rfl,0,by simp⟩

theorem Size.add (hf : Size p l s f) (hg : Size p l s g) :
    Size p l s (fun w => f w + g w) := by
  intro t
  obtain ⟨C,hC,h⟩ := hf t
  obtain ⟨D,hD,k⟩ := hg t
  refine ⟨C+D,add_nonneg hC hD,(h.and k).mono ?_⟩
  intro w hw i hi j hj
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hw.1 i hi j hj) (hw.2 i hi j hj))

theorem Size.neg (hf : Size p l s f) : Size p l s (fun w => -f w) := by
  intro t
  obtain ⟨C,hC,h⟩ := hf t
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw i hi j hj
  rw [map_neg,norm_neg]
  exact hw i hi j hj

theorem Size.weaken (hf : Size p l s f) {b d : ℕ} (hb : l ≤ b) (hd : d ≤ s) :
    Size p b d f := by
  intro t
  obtain ⟨C,hC,h⟩ := hf t
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw i hi j hj
  have := w.pos
  refine (hw i hi j hj).trans (mul_le_mul_of_nonneg_left ?_ hC)
  unfold weight
  refine (div_le_div_of_nonneg_right (pow_le_pow_right₀ w.large hb)
    (by positivity : 0 ≤ w.N^s)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ w.large hd)

theorem Size.scale (hf : Size p l s f) (r : Point J Y → ℝ) {b d : ℕ}
    (hr : ∀ w, |r w| * weight l s w ≤ weight b d w) :
    Size p b d (fun w => r w • f w) := by
  intro t
  obtain ⟨C,hC,h⟩ := hf t
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw i hi j hj
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hw i hi j hj) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hr w) hC

theorem Size.gain (hf : Size p l s f) (r : Point J Y → ℝ) (hr : ∀ w, |r w| ≤ w.N⁻¹) :
    Size p l (s+1) (fun w => r w • f w) := by
  apply hf.scale
  intro w
  refine (mul_le_mul_of_nonneg_right (hr w) (weight_pos _ _ _).le).trans_eq ?_
  simp only [weight,pow_succ,div_eq_mul_inv,mul_inv]
  ring

theorem Size.restore (hf : Size p l s f) :
    Size p (l+J) s (fun w => w.μ⁻¹ • f w) := by
  apply hf.scale
  intro w
  rw [abs_of_pos (inv_pos.mpr w.shift.1)]
  refine (mul_le_mul_of_nonneg_right w.shift.2.2.1 (weight_pos _ _ _).le).trans_eq ?_
  unfold weight
  rw [pow_add]
  ring

def divisorAt (a : ℤ) (w : Point J Y) (η : ℝ) :=
  2*(a:ℝ)*η + (a:ℝ)^2*w.μ

def Separated (c : ℝ) (a : ℤ) (w : Point J Y) :=
  ∀ η ∈ cutRegion c, c/2 ≤ |divisorAt a w η|

theorem separated (hc : 0 < c) (ha : a ≠ 0) :
    Large (fun w : Point J Y => Separated c a w) := by
  refine ⟨2*|(a:ℝ)|/c,?_⟩
  intro w hw η hη
  change c/2 ≤ |η| at hη
  have h₁ : 1 ≤ |(a:ℝ)| := by
    rcases lt_or_gt_of_ne ha with hh | hh
    · have h : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
      linarith [neg_le_abs (a:ℝ)]
    exact (show (1:ℝ) ≤ a by exact_mod_cast (show 1 ≤ a by omega)).trans (le_abs_self _)
  have h₂ : |(a:ℝ)| * w.μ ≤ c/2 := by
    refine (mul_le_mul_of_nonneg_left w.shift.2.1 (abs_nonneg _)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ w.pos]
    nlinarith [(div_le_iff₀ hc).mp hw]
  have h₃ : c/2 ≤ |2*η+(a:ℝ)*w.μ| := by
    have ht := abs_add_le (2*η+(a:ℝ)*w.μ) (-((a:ℝ)*w.μ))
    rw [add_neg_cancel_right,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_mul,abs_of_pos w.shift.1] at ht
    linarith
  rw [show divisorAt a w η = (a:ℝ)*(2*η+(a:ℝ)*w.μ) by unfold divisorAt; ring,abs_mul]
  exact h₃.trans (le_mul_of_one_le_left (abs_nonneg _) h₁)

#print axioms separated
#print axioms Size.restore
end Helmholtz.Instability.RealWindow
end
