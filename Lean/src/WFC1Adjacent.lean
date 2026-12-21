import Helmholtz.BornCancellation

/-! Lemma 6.2, TeX 2427–2479. Propagation from the immediately
adjacent comparisons with additive errors. The diagonal trace and the
initial value for propagation to a different patch must be kept separate. -/
noncomputable section
namespace Helmholtz.Instability.Patch.WFC1
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {ε : ℝ} {m : ℕ} {f : ℕ → ℂ}

def Adjacent (m : ℕ) (f : ℕ → ℂ) (x : ℕ → Y) (ε : ℝ) :=
  ∀ i, i+1 < m → ‖x (i+1) - (f (i+1) / f i) • x i‖ ≤ ε

theorem unit_ratio (hf : ∀ i, ‖f i‖ = 1) (i j : ℕ) : ‖f i / f j‖ = 1 := by
  rw [norm_div,hf,hf,div_one]

theorem interval {x : ℕ → Y} (hf : ∀ i, ‖f i‖ = 1) (h : Adjacent m f x ε)
    {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    ‖x j - (f j / f i) • x i‖ ≤ ((j-i : ℕ) : ℝ)*ε := by
  have hn (l) : f l ≠ 0 := norm_ne_zero_iff.mp (by rw [hf]; exact one_ne_zero)
  induction j, hij using Nat.le_induction with
  | base => simp [div_self (hn i)]
  | succ j hij ih =>
    have ht := dist_triangle (x (j+1))
      ((f (j+1)/f j) • x j) ((f (j+1)/f i) • x i)
    simp only [dist_eq_norm] at ht
    have ht' : ‖(f (j+1)/f j) • x j - (f (j+1)/f i) • x i‖ =
        ‖x j - (f j/f i) • x i‖ := by
      have he : f (j+1)/f i = f (j+1)/f j * (f j/f i) := by field_simp [hn j,hn i]
      rw [he,mul_smul,← smul_sub,norm_smul,unit_ratio hf,one_mul]
    rw [ht'] at ht
    refine ht.trans ((add_le_add (h j hj) (ih (by omega))).trans_eq ?_)
    rw [show j+1-i=j-i+1 by omega,Nat.cast_add,Nat.cast_one]
    ring

theorem between {x : ℕ → Y} (hf : ∀ i, ‖f i‖ = 1) (hε : 0 ≤ ε)
    (h : Adjacent m f x ε) {i j : ℕ} (hi : i < m) (hj : j < m) :
    ‖x j - (f j/f i) • x i‖ ≤ (m:ℝ)*ε := by
  rcases le_total i j with hij | hji
  · exact (interval hf h hij hj).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show j-i ≤ m by omega)) hε)
  · have he : f j/f i * (f i/f j) = 1 := by
      have hn (l) : f l ≠ 0 := norm_ne_zero_iff.mp (by rw [hf]; exact one_ne_zero)
      field_simp [hn i,hn j]
    have eq := norm_smul (f j/f i) (x i - (f i/f j) • x j)
    rw [smul_sub,smul_smul,he,one_smul,unit_ratio hf,one_mul,norm_sub_rev] at eq
    rw [eq]
    exact (interval hf h hji hi).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show i-j ≤ m by omega)) hε)

/-- A forward cone has seed propagation to the right, while its detector
travels in the opposite direction. For the other cone these roles swap. -/
def carrier (rev : Bool) (c : ℂ) (j : ℕ) := c ^ turn rev j

theorem carrier_unit {c : ℂ} (hc : ‖c‖ = 1) (rev : Bool) (j : ℕ) :
    ‖carrier rev c j‖ = 1 := by rw [carrier,norm_zpow,hc,one_zpow]

theorem carrier_ratio {c : ℂ} (hc : ‖c‖ = 1) (rev : Bool) (i j : ℕ) :
    carrier rev c j / carrier rev c i = c ^ (turn rev j - turn rev i) := by
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  exact (zpow_sub₀ hn _ _).symm

theorem carrier_next {c : ℂ} (hc : ‖c‖ = 1) (rev : Bool) (i : ℕ) :
    carrier rev c (i+1)/carrier rev c i = if rev then c⁻¹ else c := by
  rw [carrier_ratio hc]
  cases rev with
  | false => rw [show turn false (i+1) - turn false i = 1 by simp [turn],zpow_one] <;> rfl
  | true => rw [show turn true (i+1) - turn true i = -1 by simp only [turn,if_true,Nat.cast_add,Nat.cast_one]; ring,zpow_neg_one] <;> rfl

#print axioms unit_ratio
#print axioms interval
#print axioms between
#print axioms carrier_unit
#print axioms carrier_ratio
#print axioms carrier_next
end Helmholtz.Instability.Patch.WFC1

