import FinishAThree

/-! A common enlarged data interval for all three spatial scales.
This step uses the actual measured squared error and the closed
Fourier ball, without replacing either by a supremum. -/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.Main
namespace Helmholtz.Nontrapping.ShellGain.Annulus
open LongChain

variable {S : Set Medium} {F : Forward} {m n : Medium} {t h : ℝ}

theorem change_scale (Z : RadialBlocks S F) (hm : m ∈ S) (hn : n ∈ S)
    (hh : 0 < h) (ht : t ∈ Icc (h/2) (2*h)) :
    window (mismatch F m n) Z.a Z.b t ≤ 2 * window (mismatch F m n) (Z.a/2) (2*Z.b) h := by
  have ha := Z.ha
  have hb := Z.ha.trans Z.hab
  have hp := (half_pos hh).trans_le ht.1
  have lo : Z.a/2/h ≤ Z.a/t := by
    rw [show Z.a/2/h = Z.a/(2*h) by field_simp]
    exact div_le_div_of_nonneg_left ha.le hp ht.2
  have hi : Z.b/t ≤ 2*Z.b/h := by
    rw [show 2*Z.b/h = Z.b/(h/2) by field_simp]
    exact div_le_div_of_nonneg_left hb.le (half_pos hh) ht.1
  have hw := Z.integral m hm n hn (Z.a/2/h) (2*Z.b/h) (by positivity)
  have he := setIntegral_mono_set hw (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => Icc_subset_Icc lo hi hx)
  apply (sq_le_sq₀ (window_nonneg _ _ _ _) (mul_nonneg (by norm_num)
    (window_nonneg _ _ _ _))).mp
  rw [mul_pow,window_sq _ _ _ hp,window_sq _ _ _ hh,← mul_assoc]
  exact mul_le_mul (by nlinarith [ht.2]) he (integral_nonneg fun _ => sq_nonneg _)
    (by positivity)

theorem quarter_scale (Z : RadialBlocks S F) (m n : Medium)
    (hh : 0 < h) (ht : t ∈ Icc (h/2) (2*h)) :
    quarterClosed (mediumProfile m n) (Z.C₁/t) ≤
      quarterClosed (mediumProfile m n) (2*Z.C₁/h) := by
  have hb : Z.C₁/t ≤ 2*Z.C₁/h := by
    rw [show 2*Z.C₁/h = Z.C₁/(h/2) by field_simp]
    exact div_le_div_of_nonneg_left Z.hc.le (half_pos hh) ht.1
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_set (quarter_integrable (profile_continuous m n) _)
    (Eventually.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (Eventually.of_forall fun _ hx => Metric.closedBall_subset_closedBall hb hx)

theorem uniform_scale (Z : RadialBlocks S F) (hm : m ∈ S) (hn : n ∈ S)
    (hh : 0 < h) (hs : h < Z.h₀/2) (ht : t ∈ Icc (h/2) (2*h)) :
    ‖Z.op m n t‖ ≤ 4*Z.C * Real.sqrt h *
      (window (mismatch F m n) (Z.a/2) (2*Z.b) h +
      (quarterClosed (mediumProfile m n) (2*Z.C₁/h) + negativeNorm (mediumProfile m n))) := by
  have hp := (half_pos hh).trans_le ht.1
  have hC := Z.hC
  have hw := change_scale Z hm hn hh ht
  have hq := quarter_scale Z m n hh ht
  have hu : Real.sqrt t ≤ 2*Real.sqrt h := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2*Real.sqrt h)).mp
    rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hh.le]
    linarith [ht.2]
  have hn' : 0 ≤ negativeNorm (mediumProfile m n) := Real.sqrt_nonneg _
  have hq' : 0 ≤ quarterClosed (mediumProfile m n) (Z.C₁/t) := Real.sqrt_nonneg _
  have hv := Z.estimate m hm n hn t hp (by linarith [ht.2])
  rw [← mul_add] at hv
  apply hv.trans
  rw [show 4*Z.C * Real.sqrt h = (Z.C*(2*Real.sqrt h))*2 by ring,mul_assoc (Z.C*(2*Real.sqrt h)) (2:ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu hC.le)
    (by linarith) (add_nonneg (window_nonneg _ _ _ _) (add_nonneg hq' hn')) (by positivity)

/-- Proposition 4.1. Only the numerical price changes with the
prescribed annular cutoff. The Fourier ball and endpoints are common. -/
theorem general (Z : RadialBlocks S F) {φ : Plane → ℂ} (hp : Continuous φ)
    (hk : HasCompactSupport φ) (ha : Annular φ) :
    ∃ (T : ℝ → Op) (a b C d H : ℝ), SymbolOf T φ ∧ 0 < a ∧ a < b ∧ 0 < C ∧
      0 < d ∧ 0 < H ∧ ∀ m ∈ S, ∀ n ∈ S, ∀ h, 0 < h → h < d →
        ‖T h (contrast m n)‖ ≤ C * Real.sqrt h * window (mismatch F m n) a b h +
          C * Real.sqrt h * (quarterClosed (mediumProfile m n) (H/h) +
            negativeNorm (mediumProfile m n)) := by
  obtain ⟨B,hB,hb⟩ := EscapeGraph.compact_sup hp hk
  obtain ⟨T,hT,_⟩ := EscapeGraph.scaled_exists EscapeGraph.physicalFrame hp.measurable hB.le hb
  have h₁ := Z.ha
  have h₂ := Z.hh
  have h₃ := Z.hC
  have h₄ := Z.hc
  refine ⟨T,Z.a/2,2*Z.b,3*B*(4*Z.C),Z.h₀/2,2*Z.C₁,hT,
    by positivity,by linarith [Z.hab],by positivity,by positivity,by positivity,?_⟩
  intro m hm n hn h hh hs
  exact (norm_three Z ha hB hb hT hm hn hh (fun _ ht =>
    uniform_scale Z hm hn hh hs ht)).trans_eq (by ring)

#print axioms general
end Helmholtz.Nontrapping.ShellGain.Annulus
end
