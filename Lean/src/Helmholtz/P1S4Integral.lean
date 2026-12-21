import Helmholtz.P1S4Pair

/-! Lemma 4.7, lines 1155–1197, C. For a fixed energy, three times
and an output position, the low-low expression is a double integral.
This module proves the estimates in its three possible cases. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Tail Helmholtz.P1Pair
open FourierTransform
namespace Helmholtz.P1S4Integral

abbrev Field := Plane → ℂ
abbrev Kernel := Plane → Plane → ℂ

def term (L N : Field) (K : Kernel) (q v : Field) : ℂ :=
  ∫ y, N y * (v y * ∫ z, L z * (q z * K z y))

theorem envelope {N v I : Field} (hv : Integrable v) {A C : ℝ}
    (hc : 0 ≤ C) (hn : ∀ y, ‖N y‖ ≤ A) (hi : ∀ y, ‖I y‖ ≤ C) :
    ‖∫ y, N y * (v y * I y)‖ ≤ A * ((∫ y, ‖v y‖) * C) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const,← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((hv.norm.mul_const C).const_mul A) ?_
  filter_upwards with y
  rw [norm_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi y) (norm_nonneg _))
    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (hn y) (by positivity))

theorem ordinary {L N : Field} {K : Kernel} {q v : Field} (hq : Integrable q)
    (hv : Integrable v) {A B C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hl : ∀ z, ‖L z‖ ≤ A) (hn : ∀ y, ‖N y‖ ≤ B) (hk : ∀ z y, ‖K z y‖ ≤ C) :
    ‖term L N K q v‖ ≤ B * ((∫ y, ‖v y‖) * (A * ((∫ z, ‖q z‖) * C))) := by
  have hq' : 0 ≤ ∫ z, ‖q z‖ := integral_nonneg fun _ => norm_nonneg _
  exact envelope hv (by positivity) hn fun y => envelope hq hc hl (fun z => hk z y)

theorem swap {L N : Field} {K : Kernel} {q v : Field} (hq : Integrable q)
    (hv : Integrable v) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : ∀ z, ‖L z‖ ≤ A) (hn : ∀ y, ‖N y‖ ≤ B) (hk : ∀ z y, ‖K z y‖ ≤ C)
    (hL : Measurable L) (hN : Measurable N) (hK : Measurable (Function.uncurry K)) :
    term L N K q v = term N L (fun y z => K z y) v q := by
  let W := fun z y => L z * (q z * (N y * (v y * K z y)))
  have hi : Integrable (Function.uncurry W) ((volume : Measure Plane).prod volume) := by
    have h₁ := hq.norm.const_mul A
    have h₂ := (hv.norm.mul_const C).const_mul B
    refine (h₁.mul_prod h₂).mono' ?_ ?_
    · exact hL.aestronglyMeasurable.comp_fst.mul (hq.aestronglyMeasurable.comp_fst.mul
        (hN.aestronglyMeasurable.comp_snd.mul
          (hv.aestronglyMeasurable.comp_snd.mul hK.aestronglyMeasurable)))
    · filter_upwards with ⟨z,y⟩
      change ‖L z * (q z * (N y * (v y * K z y)))‖ ≤ A * ‖q z‖ * (B * (‖v y‖ * C))
      rw [mul_assoc]
      simp only [norm_mul]
      exact mul_le_mul (hl z) (mul_le_mul_of_nonneg_left (mul_le_mul (hn y)
        (mul_le_mul_of_nonneg_left (hk z y) (norm_nonneg _))
        (by positivity) hb) (norm_nonneg _)) (by positivity) ha
  calc
    _ = ∫ y, ∫ z, W z y := by
      unfold term W
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with z
      ring
    _ = ∫ z, ∫ y, W z y := (integral_integral_swap hi).symm
    _ = _ := by simp_rw [W,term,integral_const_mul]

theorem separated_difference {N a q v : Field} {K : Kernel} {b : Plane → Field}
    (hq : Integrable q) (hF : Integrable (𝓕 q)) (hv : Integrable v)
    (hi : Integrable a) (hj : ∀ y, Integrable (b y))
    (hk : ∀ y z, K z y = 𝓕⁻ (b y) z)
    {A B C S : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hbound : ∀ ξ, ‖a ξ‖ ≤ A) (hn : ∀ y, ‖N y‖ ≤ B)
    (hsize : ∀ y, (∫ η, ‖b y η‖) ≤ C)
    (hsep : ∀ y ξ η, a ξ ≠ 0 → b y η ≠ 0 → S ≤ ‖ξ-η‖) :
    ‖term (𝓕 a) N K q v‖ ≤
      B * ((∫ y, ‖v y‖) * (A * (C * ∫ ζ in exterior S, ‖𝓕 q ζ‖))) := by
  have hn' : 0 ≤ ∫ ζ in exterior S, ‖𝓕 q ζ‖ := integral_nonneg fun _ => norm_nonneg _
  unfold term
  refine envelope hv (by positivity) hn ?_
  intro y
  simp_rw [hk y]
  exact (difference hq hF hi (hj y) ha hbound (hsep y)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsize y) hn') ha)

theorem separated_sum {L N a q v : Field} {K : Kernel} {b : Plane → Field}
    (hq : Integrable q) (hv : Integrable v) (hF : Integrable (𝓕 v))
    (hi : Integrable a) (hj : ∀ z, Integrable (b z))
    (hN : N = 𝓕 a) (hk : ∀ z y, K z y = 𝓕 (b z) y)
    {A B C D F S : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hbound : ∀ ξ, ‖a ξ‖ ≤ A) (hl : ∀ z, ‖L z‖ ≤ B)
    (hsize : ∀ z, (∫ η, ‖b z η‖) ≤ C)
    (hn : ∀ y, ‖N y‖ ≤ D) (hK : ∀ z y, ‖K z y‖ ≤ F)
    (hm : Measurable L) (hm' : Measurable N) (hK' : Measurable (Function.uncurry K))
    (hsep : ∀ z ξ η, a ξ ≠ 0 → b z η ≠ 0 → S ≤ ‖ξ+η‖) :
    ‖term L N K q v‖ ≤
      B * ((∫ z, ‖q z‖) * (A * (C * ∫ ζ in exterior S, ‖𝓕 v ζ‖))) := by
  rw [swap hq hv hb hd hl hn hK hm hm' hK',hN]
  have hn' : 0 ≤ ∫ ζ in exterior S, ‖𝓕 v ζ‖ := integral_nonneg fun _ => norm_nonneg _
  unfold term
  refine envelope hq (by positivity) hl ?_
  intro z
  simp_rw [hk z]
  exact (P1Pair.sum hv hF hi (hj z) ha hbound (hsep z)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsize z) hn') ha)

#print axioms envelope
#print axioms ordinary
#print axioms swap
#print axioms separated_difference
#print axioms separated_sum
end Helmholtz.P1S4Integral
end
