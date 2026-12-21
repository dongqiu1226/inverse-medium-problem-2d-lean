import Mathlib
import Helmholtz.Block
import Helmholtz.Continuation

/-! Lines 1370–1383. From the two analytic estimates to the scalar
parameters for direct recovery. -/

noncomputable section
namespace Helmholtz.Nontrapping
open MeasureTheory Helmholtz.Continuation

/-- The nested dyadic windows are entirely contained in the measured
interval once the first lower and last upper endpoints are controlled. -/
theorem shell_window {a b κ K h₀ : ℝ} {J j N : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (lower : κ ≤ a / (1/2:ℝ)^J) (upper : b / (1/2:ℝ)^N ≤ K)
    (start : (1/2:ℝ)^J < h₀) (hj : J ≤ j) (hj' : j ≤ N) :
    (1/2:ℝ)^j < h₀ ∧
      Set.Icc (a/(1/2:ℝ)^j) (b/(1/2:ℝ)^j) ⊆ Set.Icc κ K := by
  have h1 : (1/2:ℝ)^j ≤ (1/2:ℝ)^J := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have h2 : (1/2:ℝ)^N ≤ (1/2:ℝ)^j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj'
  exact ⟨h1.trans_lt start, Set.Icc_subset_Icc
    (lower.trans (div_le_div_of_nonneg_left ha.le (by positivity) h1))
    ((div_le_div_of_nonneg_left hb.le (by positivity) h2).trans upper)⟩

/-- The d-shell loss places the continuous-radius norm inside X (j+d). -/
theorem dilation {C₁ : ℝ} {d : ℕ} (h : C₁ ≤ (2:ℝ)^(d+1)) (j : ℕ) :
    C₁ / (1/2:ℝ)^j ≤ (2:ℝ)^(j+d+1) := by
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one, Nat.add_assoc, pow_add, mul_comm C₁]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Input before the block estimate is converted into a squared shell
bound. The same function e, cutoff and constants are used for every j. -/
structure RealMeasurements (K D Y A Λ₀ : ℝ) (J d N : ℕ) (X F : ℕ → ℝ) where
  e : ℝ → ℝ
  op : ℝ → Signal
  X₀ : ℝ → ℝ
  a : ℝ
  b : ℝ
  C : ℝ
  C₁ : ℝ
  h₀ : ℝ
  κ : ℝ
  δ : ℝ
  ha : 0 < a
  hab : a < b
  hδ : 0 ≤ δ
  hC : 0 ≤ C
  hC₁ : 0 < C₁
  small : (1/2:ℝ)^J < h₀
  lower : κ ≤ a / (1/2:ℝ)^J
  upper : J ≤ N → b / (1/2:ℝ)^N ≤ K
  cost : 2 * C ^ 2 ≤ A
  penalty : Real.sqrt (b-a) * δ ≤ Λ₀ * D
  data : ∀ k ∈ Set.Icc κ K, 0 ≤ e k ∧ e k ≤ δ
  integral : IntegrableOn (fun k => e k ^ 2) (Set.Icc κ K)
  dilate : C₁ ≤ (2:ℝ) ^ (d+1)
  mono : ∀ x y : ℝ, 0 < x → x ≤ y → X₀ x ≤ X₀ y
  radius : ∀ j, X j = X₀ ((2:ℝ) ^ (j+1))
  cutoff : ∀ j, F j ≤ ‖op ((1/2:ℝ)^j)‖
  block : ∀ h : ℝ, 0 < h → h < h₀ →
    ‖op h‖ ≤ C * Real.sqrt h * window e a b h + C * Real.sqrt h * (X₀ (C₁/h) + Y)

/-- Lines 1378–1383, in the squared form actually used by the bootstrap. -/
theorem high_shell {K D Y A Λ₀ : ℝ} {J d N : ℕ} {X F : ℕ → ℝ}
    (m : RealMeasurements K D Y A Λ₀ J d N X F) (hf : ∀ j, 0 ≤ F j)
    (j : ℕ) (hj : J ≤ j) (hend : j + d ≤ N) :
    F j ^ 2 ≤ A * (1/2:ℝ) ^ j * ((Λ₀ * D + Y) ^ 2 + X (j+d) ^ 2) := by
  obtain ⟨hh, hsub⟩ := shell_window m.ha (m.ha.trans m.hab)
    m.lower (m.upper (by omega)) m.small hj (by omega)
  let h := (1/2:ℝ)^j
  have hh0 : 0 < h := by unfold h; positivity
  have hC := m.hC
  have hC₁ := m.hC₁
  have hX : m.X₀ (m.C₁/h) ≤ X (j+d) := by
    rw [m.radius]
    exact m.mono _ _ (by positivity) (dilation m.dilate j)
  have hb : F j ≤ m.C * Real.sqrt h * window m.e m.a m.b h +
      m.C * Real.sqrt h * (X (j+d) + Y) :=
    (m.cutoff j).trans ((m.block h hh0 hh).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hX le_rfl) (by positivity))))
  have bound := block_to_shell hh0 m.hab.le hC (hf j) m.hδ (m.integral.mono_set hsub)
    (fun k hk => m.data k (hsub hk)) (add_le_add m.penalty (le_refl Y)) hb
  exact bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right m.cost hh0.le) (by positivity))

/-- Estimate P_{κ/α}(N) from the upper bound N ≤ R κ. The constants are
independent of κ, δ and K. -/
theorem price_linear {κ K₁ R n : ℝ} (hκ : 0 < κ) (hK : κ ≤ K₁)
    (hn : 0 ≤ n) (hR : 0 ≤ R) (hcap : n ≤ R * κ) :
    price K₁ n ≤ R * Real.log (Real.exp 1 + R) * κ := by
  have hK₁ := hκ.trans_le hK
  have hratio : n / K₁ ≤ R := (div_le_iff₀ hK₁).mpr
    (hcap.trans (mul_le_mul_of_nonneg_left hK hR))
  have hlog : 0 ≤ Real.log (Real.exp 1 + R) :=
    zero_le_one.trans (Helmholtz2D.Radius.log_lower hR)
  calc
    price K₁ n ≤ n * Real.log (Real.exp 1 + R) := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (add_le_add le_rfl hratio)) hn
    _ ≤ R * κ * Real.log (Real.exp 1 + R) := mul_le_mul_of_nonneg_right hcap hlog
    _ = _ := by ring

/-- The constant at the lower endpoint of the measurement interval is
separated from the penalty that changes with κ (line 1375). -/
theorem small_ball_real {X : ℝ → ℝ} {Y K₁ δE δ C₀ C c R κ k₀ : ℝ} {N J : ℕ}
    (hk : 0 < κ) (hk₁ : κ ≤ K₁) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (he : 0 ≤ δE) (heδ : δE ≤ δ) (hR : 0 ≤ R)
    (hN : C₀ * K₁ ≤ (N:ℝ)) (hN' : (N:ℝ) ≤ R*κ) (hj : (2:ℝ)^J ≤ c*N)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → X x ≤ X y)
    (hball : FourierBallBound X K₁ δE Y C₀ C c) :
    let σ := C * (R * Real.log (Real.exp 1 + R))
    X ((2:ℝ)^J) ≤ C * Real.exp (σ * k₀) * (Real.exp (σ * (κ-k₀)) * δ)
      + C * Real.exp (-((2:ℝ)^J)) * Y := by
  intro σ
  have hprice : C * price K₁ N ≤ σ * κ := by
    unfold σ
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (price_linear hk hk₁ (by positivity) hR hN') hC
  have hdata := mul_le_mul (Real.exp_le_exp.mpr hprice) heδ he (Real.exp_pos _).le
  have ht := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hj)) hY
  calc
    _ ≤ X (c * N) := hmono _ _ (by positivity) hj
    _ ≤ _ := hball N hN
    _ ≤ C * (Real.exp (σ * κ) * δ + Real.exp (-((2:ℝ)^J)) * Y) :=
      mul_le_mul_of_nonneg_left (add_le_add hdata ht) hC
    _ = _ := by
      rw [show σ*κ = σ*k₀ + σ*(κ-k₀) by ring, Real.exp_add]
      ring

#print axioms shell_window
#print axioms dilation
#print axioms high_shell
#print axioms price_linear
#print axioms small_ball_real

end Helmholtz.Nontrapping
end
