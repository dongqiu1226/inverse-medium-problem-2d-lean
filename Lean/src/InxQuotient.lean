import InxDivisor

/-!
TeX 2354–2359. Uniform mixed derivative estimates for the divisor
and its inverse, with a single fixed polynomial order l. Constants
depend on the derivative order and the separated chart, never on k.
-/
noncomputable section
open scoped BigOperators

namespace Helmholtz.Instability.OffAxis
variable {S I : Type*} [AddCommGroup S] [Module ℝ S] {p : Jets S I} {c R : ℝ}
  {a : ℤ} {J l s : ℕ} {u : Family S}

def slope (a : ℤ) (j : ℕ) := 2*|(a:ℝ)| * j
def ceiling (a : ℤ) (R : ℝ) := 2*|(a:ℝ)| * R+(a:ℝ)^2

theorem slope_bound (a : ℤ) {j t : ℕ} (hj : j ≤ t) :
    ‖((2*(a:ℝ)*j:ℝ):ℂ)‖ ≤ slope a t := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)

theorem divisor_ceiling {N : ℕ} {k η : ℝ} (hJ : 0 < J)
    (hN : 1 ≤ N) (hk : Band J N k) (hη : |η| ≤ R) :
    |divisor a η N k| ≤ ceiling a R := by
  have hμ := two_scale hN hk hJ
  have hn := (band_data hN hk).1
  have he : shift N k ≤ 1 := hμ.2.1.trans (inv_le_one_of_one_le₀ hn)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_mul,abs_of_nonneg (sq_nonneg (a:ℝ)),abs_of_pos hμ.1]
  exact add_le_add (mul_le_mul_of_nonneg_left hη (by positivity))
    (mul_le_of_le_one_right (by positivity) he)

theorem lead_preserves (hp : Chart p c R) (hc : 0 < c) (hR : 0 ≤ R)
    (ha : a ≠ 0) (hJ : 0 < J) (h : Grade p J l s u) :
    Grade p J l s (lead hp a u) := by
  intro t
  obtain ⟨C,M,hC,hM⟩ := h t
  have hd : 0 ≤ ceiling a R := by unfold ceiling; positivity
  have he : 0 ≤ slope a t := by unfold slope; positivity
  refine ⟨(ceiling a R + slope a t)*C,max M (largeAt a c),by positivity,?_⟩
  intro N hn hN k hk i hi j hj
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hn
  have hsafe := safe_band ha hc hJ hN h₁ hk
  have hh := hM N h₀ hN k hk i hi
  rw [jet_rule hp a hsafe,mul_assoc (ceiling a R + slope a t) C,add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul (divisor_ceiling hJ hN hk (hp.upper i)) (hh j hj) (norm_nonneg _) hd)
    (mul_le_mul (slope_bound a hj) (hh (j-1) (by omega)) (norm_nonneg _) he)

theorem affine_estimate {A B x y : ℂ} {H D F : ℝ}
    (hc : 0 < c) (hA : c/2 ≤ ‖A‖) (hB : ‖B‖ ≤ H) (hy : ‖y‖ ≤ D*F)
    {C : ℝ} (h : ‖A*x+B*y‖ ≤ C*F) :
    ‖x‖ ≤ ((C+H*D)/(c/2))*F := by
  have he : c/2*‖x‖ ≤ C*F+H*(D*F) := by
    calc
      _ ≤ ‖A‖ * ‖x‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
      _ = ‖A*x+B*y-B*y‖ := by rw [add_sub_cancel_right,norm_mul]
      _ ≤ _ := (norm_sub_le _ _).trans
        (add_le_add h ((norm_mul _ _).le.trans
          (mul_le_mul hB hy (norm_nonneg _) ((norm_nonneg B).trans hB))))
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hc)]
  linarith

theorem quotient_preserves (hp : Chart p c R) (hc : 0 < c) (ha : a ≠ 0)
    (hJ : 0 < J) (h : Grade p J l s u) :
    Grade p J l s (quotient hp hc a u) := by
  intro t
  obtain ⟨C,M,hC,hM⟩ := h t
  let v := quotient hp hc a u
  let N₀ := max M (largeAt a c)
  have hstep (N : ℕ) (hn : N₀ ≤ N) (hN : 1 ≤ N) (k : ℝ) (hk : Band J N k)
      (i : I) (hi : p.tier i ≤ t) (j : ℕ) (hj : j ≤ t) :
      c/2 ≤ ‖(divisor a (p.eta i) N k:ℂ)‖ ∧
      ‖(divisor a (p.eta i) N k:ℂ)*p.value i j (v N k) +
        ((2*(a:ℝ)*j:ℝ):ℂ)*p.value i (j-1) (v N k)‖ ≤ C*cost l s N k := by
    obtain ⟨h₀,h₁⟩ := max_le_iff.mp hn
    have hsafe := safe_band ha hc hJ hN h₁ hk
    constructor
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact hsafe _ (hp.lower i)
    · rw [← jet_rule hp a hsafe,show lead hp a v = u from exact_division hp hc a u]
      exact hM N h₀ hN k hk i hi j hj
  have hnested (j : ℕ) (hj : j ≤ t) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ k : ℝ, Band J N k →
      ∀ i : I, p.tier i ≤ t → ‖p.value i j (v N k)‖ ≤ D*cost l s N k := by
    induction j with
    | zero =>
      refine ⟨C/(c/2),by positivity,?_⟩
      intro N hn hN k hk i hi
      obtain ⟨hA,he⟩ := hstep N hn hN k hk i hi 0 hj
      simp only [Nat.cast_zero,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,norm_mul] at he
      rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hc),mul_comm]
      exact (mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans he
    | succ j ih =>
      obtain ⟨D,hD,hd⟩ := ih (by omega)
      have hh : 0 ≤ slope a t := by unfold slope; positivity
      refine ⟨(C+slope a t*D)/(c/2),by positivity,?_⟩
      intro N hn hN k hk i hi
      obtain ⟨hA,he⟩ := hstep N hn hN k hk i hi (j+1) hj
      exact affine_estimate hc hA (slope_bound a hj) (hd N hn hN k hk i hi) he
  choose D hW using hnested
  have hD := fun j hj ↦ (hW j hj).1
  have hd := fun j hj ↦ (hW j hj).2
  let W := ∑ j ∈ Finset.range (t+1), if hj : j ≤ t then D j hj else 0
  have hwn (j : ℕ) (_ : j ∈ Finset.range (t+1)) :
      0 ≤ (if hj : j ≤ t then D j hj else 0) := by
    split
    · exact hD j (by assumption)
    · exact le_rfl
  refine ⟨W,N₀,Finset.sum_nonneg hwn,?_⟩
  intro N hn hN k hk i hi j hj
  have hw : D j hj ≤ W := by
    have hh := Finset.single_le_sum hwn (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    simpa only [dif_pos hj] using hh
  exact (hd j hj N hn hN k hk i hi).trans
    (mul_le_mul_of_nonneg_right hw (cost_pos hN hk l s).le)

#print axioms slope_bound
#print axioms divisor_ceiling
#print axioms lead_preserves
#print axioms affine_estimate
#print axioms quotient_preserves

end Helmholtz.Instability.OffAxis
end
