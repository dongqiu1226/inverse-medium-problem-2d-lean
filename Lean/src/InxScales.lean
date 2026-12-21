import InxHarmonics

/-!
TeX 2311–2319 and 2348–2362. The lower and upper endpoints of the
window are both retained. Integer orders in the symbol iteration
imply estimates at every prescribed positive real exponent.
-/
noncomputable section
open Set

namespace Helmholtz.Instability.OffAxis

def Band (J N : ℕ) (k : ℝ) := (N:ℝ)^2 ≤ k ∧ k ≤ (N:ℝ)^J

def shift (N : ℕ) (k : ℝ) := k⁻¹ * (N:ℝ)
def cost (l s N : ℕ) (k : ℝ) := k^l/(N:ℝ)^s

variable {N J : ℕ} {k : ℝ}

theorem band_data (hN : 1 ≤ N) (hk : Band J N k) :
    1 ≤ (N:ℝ) ∧ 1 ≤ k ∧ 0 < k := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := (one_le_pow₀ hn).trans hk.1
  exact ⟨hn,hp,zero_lt_one.trans_le hp⟩

theorem two_scale (hN : 1 ≤ N) (hk : Band J N k) (hJ : 0 < J) :
    0 < shift N k ∧ shift N k ≤ (N:ℝ)⁻¹ ∧
    (N:ℝ)⁻¹ ≤ (k⁻¹)^((J:ℝ)⁻¹) ∧ (shift N k)⁻¹ ≤ k ∧
    k⁻¹ / shift N k = (N:ℝ)⁻¹ := by
  obtain ⟨hn,_,hp⟩ := band_data hN hk
  have hn' := zero_lt_one.trans_le hn
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  refine ⟨by unfold shift; positivity,?_,?_,?_,?_⟩
  · rw [shift,inv_mul_le_iff₀ hp]
    calc
      _ = (N:ℝ)^2 * (N:ℝ)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hk.1 (by positivity)
  · have he := Real.rpow_le_rpow (by positivity : 0 ≤ ((N:ℝ)^J)⁻¹)
      (by simpa only [one_div] using one_div_le_one_div_of_le hp hk.2 :
        ((N:ℝ)^J)⁻¹ ≤ k⁻¹) (inv_nonneg.mpr hj.le)
    rw [← inv_pow,← Real.rpow_natCast,← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hj.ne',Real.rpow_one] at he
    exact he
  · rw [shift,mul_inv,inv_inv]
    exact mul_le_of_le_one_right hp.le (inv_le_one_of_one_le₀ hn)
  · unfold shift
    field_simp

theorem cost_pos (hN : 1 ≤ N) (hk : Band J N k) (l s : ℕ) :
    0 < cost l s N k := by
  obtain ⟨hn,_,hp⟩ := band_data hN hk
  have hu := zero_lt_one.trans_le hn
  unfold cost
  positivity

theorem cost_antitone (hN : 1 ≤ N) (hk : Band J N k) (l : ℕ) {s t : ℕ} (h : s ≤ t) :
    cost l t N k ≤ cost l s N k := by
  obtain ⟨hn,_,hp⟩ := band_data hN hk
  have hu := zero_lt_one.trans_le hn
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hn h)

theorem cost_succ (l s N : ℕ) (k : ℝ) :
    cost l (s+1) N k = cost l s N k / N := by
  simp only [cost,pow_succ,div_eq_mul_inv,mul_inv,mul_assoc]

theorem finite_order (hN : 1 ≤ N) (hk : Band J N k) {l s : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hs : (J:ℝ)*(M+l) ≤ s) : cost l s N k ≤ k^(-M) := by
  obtain ⟨hn,_,hp⟩ := band_data hN hk
  have hu := zero_lt_one.trans_le hn
  have h : k^(M+l) ≤ (N:ℝ)^s := by
    calc
      _ ≤ ((N:ℝ)^J)^(M+l) := Real.rpow_le_rpow hp.le hk.2 (by positivity)
      _ = (N:ℝ)^((J:ℝ)*(M+l)) := by
        rw [← Real.rpow_natCast (N:ℝ) J,← Real.rpow_mul hu.le]
      _ ≤ _ := by
        rw [← Real.rpow_natCast (N:ℝ) s]
        exact Real.rpow_le_rpow_of_exponent_le hn hs
  rw [Real.rpow_add hp,Real.rpow_natCast] at h
  rw [cost,Real.rpow_neg hp.le,← one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by simpa [one_mul,mul_comm] using h)

def divisor (a : ℤ) (η : ℝ) (N : ℕ) (k : ℝ) :=
  2*(a:ℝ)*η + (a:ℝ)^2 * shift N k

theorem divisor_floor (hN : 1 ≤ N) (hk : Band J N k) (hJ : 0 < J)
    {a : ℤ} {c η : ℝ} (ha : a ≠ 0) (hc : 0 < c) (hη : c/2 ≤ |η|)
    (hlarge : 2*|(a:ℝ)| ≤ c*N) :
    c/2 ≤ |divisor a η N k| := by
  have hμ := two_scale hN hk hJ
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hu : 1 ≤ |(a:ℝ)| := by
    rcases lt_or_gt_of_ne ha with h | h
    · have hh : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
      linarith [neg_le_abs (a:ℝ)]
    · have hh : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      exact hh.trans (le_abs_self _)
  have hm : |(a:ℝ)| * shift N k ≤ c/2 := by
    refine (mul_le_mul_of_nonneg_left hμ.2.1 (abs_nonneg _)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ hn]
    linarith
  have h : |2*η+(a:ℝ)*shift N k| ≥ c/2 := by
    have hv := abs_add_le (2*η + (a:ℝ)*shift N k) (-((a:ℝ)*shift N k))
    rw [← sub_eq_add_neg,add_sub_cancel_right,abs_neg,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_mul (a:ℝ),abs_of_pos hμ.1] at hv
    linarith
  rw [divisor,show 2*(a:ℝ)*η + (a:ℝ)^2 * shift N k =
    (a:ℝ)*(2*η+(a:ℝ)*shift N k) by ring,abs_mul]
  exact h.trans (le_mul_of_one_le_left (by positivity) hu)

#print axioms band_data
#print axioms two_scale
#print axioms cost_pos
#print axioms cost_antitone
#print axioms cost_succ
#print axioms finite_order
#print axioms divisor_floor

end Helmholtz.Instability.OffAxis
end
