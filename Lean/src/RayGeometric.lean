import RaySchur

/-!
Lemma 5.7 (lem:stationary). Polar integration and the row estimates
are imposed on one and the same geometric kernel. This removes the
integrability hypothesis depending on the L² source in normal_pair.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

theorem rows_integrable {K : Kernel} {B : ℝ} (hs : Schur K B) (w : Contrast) :
    ∀ᵐ x ∂area, Integrable (fun y => K x y * w y) area := by
  filter_upwards [hs.2.2.1,(major_both hs w).1.prod_right_ae] with x hr hi
  have hmeas := hr.1.aestronglyMeasurable.mul (Lp.stronglyMeasurable w).aestronglyMeasurable
  refine (hr.1.abs.add hi).mono' hmeas ?_
  filter_upwards with y
  change ‖K x y * w y‖ ≤ |K x y| + |K x y| * (w y)^2
  rw [Real.norm_eq_abs,abs_mul]
  have hv : |w y| ≤ 1 + (w y)^2 := by
    nlinarith [sq_nonneg (|w y|-1/2),sq_abs (w y)]
  linarith only [mul_le_mul_of_nonneg_left hv (abs_nonneg (K x y))]

theorem radial_integrable {j : Kernel} {B : ℝ} (hs : Schur (normal j) B) (w : Contrast) :
    ∀ᵐ x ∂area, Integrable (fun y => source w y / j x y) volume := by
  filter_upwards [rows_integrable hs w] with x hx
  have he : (fun y => source w y / j x y) =
      D.indicator (fun y => normal j x y * w y * (1/2)) := by
    funext y
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy,source,indicator_of_mem hy,normal]
      ring
    · simp [source,hy]
  rw [he,integrable_indicator_iff measurableSet_ball]
  exact hx.mul_const _

theorem geometric_pair {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {Q : Entry} {P : Center}
    (hq : PullbackNull b Q) (hp : Through n τ Q P) (hs : Santalo n b u τ Q)
    {j : Kernel} (hl : PolarLaw n u τ Q P j)
    (hm : Measurable (Function.uncurry j)) {B : ℝ} (hk : Schur (normal j) B)
    {v w : Contrast} (hv : Supported v) (hw : Supported w) :
    inner ℝ (J n v) (J n w) = pairing (normal j) v w := by
  refine normal_pair hn hrep hq hp hs hl ?_ hv hw (radial_integrable hk w)
  filter_upwards with x
  exact hm.comp (measurable_const.prodMk measurable_id)

theorem form_transpose {K : Kernel} {v : Contrast} (hi : Integrable (score K v) square) :
    form (flipK K) v = form K v := by
  have he : score (flipK K) v = score K v ∘ Prod.swap := by
    funext p
    change v p.1 * (K p.2 p.1 * v p.2) = v p.2 * (K p.2 p.1 * v p.1)
    ring
  have hi' : Integrable (score (flipK K) v) square := by
    rw [he]
    exact hi.swap
  rw [← score_integral hi',← score_integral hi,he]
  exact integral_prod_swap _

/-- A measured kernel may be asymmetric. Only its symmetric part enters
the real quadratic form. No estimate on the antisymmetric term is used. -/
theorem form_comparison {H K E : Kernel} {a B C : ℝ}
    (hk : Schur K C) (he : Schur E B) (v : Contrast)
    (hi : Integrable (score H v) square)
    (hpt : ∀ᵐ p ∂square,
       H p.1 p.2 + H p.2 p.1 = 2 * (a * K p.1 p.2 + E p.1 p.2)) :
    |form H v - a * form K v| ≤ B * ‖v‖^2 := by
  obtain ⟨hik,_⟩ := schur_form hk v
  obtain ⟨hie,hb⟩ := schur_form he v
  have h : (∫ p, score H v p + (score H v ∘ Prod.swap) p ∂square) =
      ∫ p, 2 * (a * score K v p + score E v p) ∂square := by
    apply integral_congr_ae
    filter_upwards [hpt] with p hp
    change v p.1 * (H p.1 p.2 * v p.2) + v p.2 * (H p.2 p.1 * v p.1) =
        2 * (a * (v p.1 * (K p.1 p.2 * v p.2)) + v p.1 * (E p.1 p.2 * v p.2))
    linear_combination (v p.1 * v p.2) * hp
  have hswap : (∫ p, (score H v ∘ Prod.swap) p ∂square) = ∫ p, score H v p ∂square :=
    integral_prod_swap (score H v)
  rw [integral_add hi hi.swap,hswap,
    integral_const_mul,integral_add (hik.const_mul a) hie,integral_const_mul,
    score_integral hi,score_integral hik,score_integral hie] at h
  rw [show form H v - a * form K v = form E v by linarith]
  exact hb

#print axioms rows_integrable
#print axioms radial_integrable
#print axioms geometric_pair
#print axioms form_transpose
#print axioms form_comparison
end Helmholtz.Interfaces.RayForms
end
