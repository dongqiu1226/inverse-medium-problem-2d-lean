import Helmholtz.P1S6Strong

/-! Section 6. Removing one mode and commuting the projection with the real resolvent. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def coefficient (f e : ℝ → ℝ) := pair f e / pair e e
def remove (f e : ℝ → ℝ) (y : ℝ) := f y - coefficient f e * e y

variable {f g e : ℝ → ℝ} {q : ℝ} {m j : ℕ}

theorem pair_remove (hf : Decays f) (he : Decays e) (hg : Decays g) :
    pair (remove f e) g = pair f g - coefficient f e * pair e g := by
  unfold remove
  rw [pair_symm _ g,pair_sub hg hf (he.scale _),pair_scale,
    pair_symm g e,pair_symm g f]

theorem remove_contracts (hf : Decays f) (he : Decays e)
    (hp : 0 < pair e e) : pair (remove f e) (remove f e) ≤ pair f f := by
  unfold remove
  rw [pair_square hf he, pair_symm e f]
  have hh : coefficient f e * pair e e = pair f e := div_mul_cancel₀ _ hp.ne'
  have hn := mul_nonneg (sq_nonneg (coefficient f e)) hp.le
  linear_combination 2 * coefficient f e * hh + hn

theorem Strong.shifted_decay (hf : Strong q f) (ξ : ℝ) : Decays (shifted q ξ f) :=
  hf.rhs.add (hf.toDecays.scale _)

theorem Strong.shift_coefficient (hf : Strong q f) (hm : (m:ℝ) < q) (ξ : ℝ) :
    coefficient (shifted q ξ f) (mode q m) =
      (ξ^2-(q-m)^2)*coefficient f (mode q m) := by
  unfold coefficient shifted
  rw [pair_symm _ (mode q m), pair_add (mode_regular _ hm).toDecays hf.rhs
    (hf.toDecays.scale _),pair_scale,pair_symm (mode q m) f,
    pair_symm (mode q m) (transverse q f), hf.mode_pair hm]
  ring

theorem Strong.shift_remove (hf : Strong q f) (hm : (m:ℝ) < q) (ξ : ℝ) :
    shifted q ξ (remove f (mode q m)) =
      remove (shifted q ξ f) (mode q m) := by
  funext y
  rw [remove,hf.shift_coefficient hm]
  unfold shifted remove
  rw [sub_transverse q hf.toRegular (mode_regular _ hm),funext (mode_state q m)]
  ring

theorem Complement.remove_next (hm : (m:ℝ) < q) (hf : Decays f)
    (ho : Complement q m f) : Complement q (m+1) (remove f (mode q m)) := by
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj
  · rw [pair_remove hf (mode_regular _ hm).toDecays (mode_regular _ hm).toDecays,
      coefficient,div_mul_cancel₀ _ (mode_pos hm).ne',sub_self]
  · have hlt : (j:ℝ) < m := by exact_mod_cast hj
    rw [pair_remove hf (mode_regular _ hm).toDecays (mode_regular _ (hlt.trans hm)).toDecays,
      ho j hj, pair_symm (mode q m) (mode q j), mode_orthogonal hj hm,mul_zero,sub_zero]

#print axioms pair_remove
#print axioms remove_contracts
#print axioms Strong.shifted_decay
#print axioms Strong.shift_coefficient
#print axioms Strong.shift_remove
#print axioms Complement.remove_next
end Helmholtz.Instability.P1Strip
