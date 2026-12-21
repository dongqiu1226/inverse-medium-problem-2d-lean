import OpticalContinuity
import NearField

/- A simultaneous estimate for variable flight times and the paths
rescaled to [0,1]. The constants do not deteriorate when endpoints
approach each other. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {m n : Plane → ℝ} {X P Y Q : ℝ → Plane} {T S δ : ℝ}

theorem scaled_hits (hm : Coefficient m 2)
    (h₀ : ∀ z, |m z-1| ≤ 1/2000) (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hd : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (h : solves m X P) (k : solves m Y Q)
    (he : energy m X P 0 = 1) (hk : energy m Y Q 0 = 1) (hx : X 0 = Y 0)
    (ht : T ∈ Icc (0:ℝ) 2) (hs : S ∈ Icc (0:ℝ) 2) (hts : T ≤ S)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ‖X (T*u)-Y (S*u)‖ ≤ 3*‖X T-Y S‖ := by
  have ha := (flight_estimate hm.diff h₀ h₁ hf hd h k he hk hx ht.1 hts hs.2).1
  have hb := (flight_estimate hm.diff h₀ h₁ hf hd h k he hk hx
    (mul_nonneg ht.1 hu.1) (mul_le_mul_of_nonneg_right hts hu.1)
    ((mul_le_of_le_one_right hs.1 hu.2).trans hs.2)).2.2.2
  have hv : (T*u) • P 0-(S*u) • Q 0 = u • (T • P 0-S • Q 0) := by
    rw [smul_sub,smul_smul,smul_smul,mul_comm u T,mul_comm u S]
  rw [hv] at hb
  have hw : ‖u • (T • P 0-S • Q 0)‖ ≤ ‖X T-Y S‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans ha
  have hv' := norm_sub_norm_le (X (T*u)-Y (S*u)) ((2:ℝ) • u • (T • P 0-S • Q 0))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hv'
  linarith

def comparisonRate : ℝ := 2*(2+loss 4)*Real.exp (rate 2*2)

theorem comparisonRate_pos : 0 < comparisonRate := by
  have h := loss_pos (by norm_num : (0:ℝ)≤4)
  unfold comparisonRate
  positivity

theorem reference_curve (hm : Coefficient m 2) (hn : Coefficient n 2)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/4) (h : C1Close m n δ)
    (hy : solves n Y Q) (he : energy n Y Q 0 = 1) :
    ∃ Z R : ℝ → Plane, solves m Z R ∧ energy m Z R 0 = 1 ∧ Z 0 = Y 0 ∧
      ∀ t ∈ Icc (0:ℝ) 2, ‖Z t-Y t‖ ≤ comparisonRate*δ := by
  have hv := momentum_square hn.diff hn.pos hy he 0
  obtain ⟨q,hq,hp⟩ := match_momentum hm hn hδ h hv
  obtain ⟨Z,R,hz,hr,hs,hE⟩ := hamilton_exists hm (Y 0) q hq
  refine ⟨Z,R,hs,hE 0,hz,?_⟩
  intro t ht
  have h₀ : ‖(Z 0,R 0)-(Y 0,Q 0)‖ ≤ 2*δ := by
    rw [Prod.norm_def,hz,hr]
    apply max_le
    · change ‖Y 0-Y 0‖ ≤ 2*δ
      rw [sub_self,norm_zero]
      positivity
    exact hp
  have hu : ‖Z t-Y t‖ ≤ ‖(Z t,R t)-(Y t,Q t)‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hc := one_sided_comparison hm hn hδ (by norm_num at hd ⊢ <;> exact hd) h hs hy (hE 0) he t
  rw [abs_of_nonneg ht.1,show (2:ℝ)*2 = 4 by norm_num] at hc
  have hl := loss_pos (by norm_num : (0:ℝ) ≤ 4)
  have hR : 0 ≤ rate 2 := zero_le_one.trans (rate_lower (by norm_num))
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hR)
  apply (hu.trans hc).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add h₀ (le_refl (loss 4*δ)))
    (by norm_num : (0:ℝ) ≤ 2)) h₁ (by positivity) (by positivity)).trans
  unfold comparisonRate
  exact le_of_eq (by ring)

theorem two_point_continuity (hm : Coefficient m 2) (hn : Coefficient n 2)
    (h₀ : ∀ z, |m z-1| ≤ 1/2000) (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hD : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/4) (h : C1Close m n δ)
    (hx : solves m X P) (hy : solves n Y Q)
    (he : energy m X P 0 = 1) (hk : energy n Y Q 0 = 1) (ha : X 0 = Y 0)
    (ht : T ∈ Icc (0:ℝ) 2) (hs : S ∈ Icc (0:ℝ) 2) (hb : X T = Y S)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ‖X (T*u)-Y (S*u)‖ ≤ 4*comparisonRate*δ := by
  obtain ⟨Z,R,hz,hE,h₃,h₄⟩ := reference_curve hm hn hδ hd h hy hk
  have h₅ : ‖X T-Z S‖ ≤ comparisonRate*δ := by
    rw [hb,norm_sub_rev]
    exact h₄ S hs
  have h₆ : ‖X (T*u)-Z (S*u)‖ ≤ 3*‖X T-Z S‖ := by
    rcases le_total T S with hts|hts
    · exact scaled_hits hm h₀ h₁ hf hD hx hz he hE (ha.trans h₃.symm) ht hs hts hu
    rw [norm_sub_rev (X (T*u)),norm_sub_rev (X T)]
    exact scaled_hits hm h₀ h₁ hf hD hz hx hE he (h₃.trans ha.symm) hs ht hts hu
  have h₇ := h₄ (S*u) ⟨mul_nonneg hs.1 hu.1,(mul_le_of_le_one_right hs.1 hu.2).trans hs.2⟩
  have h₈ := norm_sub_le (X (T*u)-Z (S*u)) (Y (S*u)-Z (S*u))
  rw [sub_sub_sub_cancel_right,norm_sub_rev (Y (S*u))] at h₈
  linarith

#print axioms scaled_hits
#print axioms comparisonRate_pos
#print axioms reference_curve
#print axioms two_point_continuity
end Helmholtz.Concentration.Virial
end
