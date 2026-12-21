import Helmholtz.P1S4Mass
import Helmholtz.P1S4Frequency

/-! Lemma 4.7, lines 1174–1197, C. Once the test cells are small,
one of the three propagators is negligible or one of the two multiplier
tails supplies the gain. All four polynomial losses are explicit. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Mass Helmholtz.P1S4Frequency Helmholtz.P1S4Integral
open FourierTransform
namespace Helmholtz.P1S4Triple

structure Spectra (L N : Field) (K : Kernel) (U h ρ : ℝ) (w : Ends) where
  a : Field
  b : Plane → Field
  c : Field
  d : Plane → Field
  ia : Integrable a
  ib : ∀ y, Integrable (b y)
  ic : Integrable c
  id : ∀ z, Integrable (d z)
  ampA : ∀ ξ, ‖a ξ‖ ≤ U
  ampB : ∀ y, (∫ η, ‖b y η‖) ≤ U
  ampC : ∀ ξ, ‖c ξ‖ ≤ U
  ampD : ∀ z, (∫ η, ‖d z η‖) ≤ U
  left : L = 𝓕 a
  middleZ : ∀ y z, K z y = 𝓕⁻ (b y) z
  middleY : ∀ z y, K z y = 𝓕 (d z) y
  right : N = 𝓕 c
  first : ∀ ξ, a ξ ≠ 0 → box h ρ (w 1).2 ξ
  second : ∀ y η, b y η ≠ 0 → box h ρ (w 2).2 η
  third : ∀ z η, d z η ≠ 0 → box h ρ (w 3).2 η
  fourth : ∀ ξ, c ξ ≠ 0 → box h ρ (w 5).2 ξ

structure KernelBounds (L N : Field) (K : Kernel) (U : ℝ) : Prop where
  left : ∀ z, ‖L z‖ ≤ U
  middle : ∀ z y, ‖K z y‖ ≤ U
  right : ∀ y, ‖N y‖ ≤ U
  measL : Measurable L
  measK : Measurable (Function.uncurry K)
  measN : Measurable N

def MissBounds (L N : Field) (K : Kernel) (Ψ : Fin 3 → Flow)
    (t : Times) (w : Ends) (r G : ℝ) : Prop :=
  (r < dist (Ψ 0 (-t 0) (w 0)) (w 1) → ∀ z, ‖L z‖ ≤ G) ∧
  (r < dist (Ψ 1 (t 1) (w 2)) (w 3) → ∀ z y, ‖K z y‖ ≤ G) ∧
  (r < dist (Ψ 2 (-t 2) (w 4)) (w 5) → ∀ y, ‖N y‖ ≤ G)

theorem missed {L N q v : Field} {K : Kernel} {U G Q V S : ℝ}
    (hu : 0 ≤ U) (hg : 0 ≤ G) (hq : Mass q S U G Q) (hv : Mass v S U G V)
    (hk : KernelBounds L N K U) {Ψ : Fin 3 → Flow} {t : Times} {w : Ends} {r : ℝ}
    (hm : MissBounds L N K Ψ t w r G) (hs : misses Ψ t w r) :
    ‖term L N K q v‖ ≤ U^4 * G * Q * V := by
  have hq' : 0 ≤ ∫ z, ‖q z‖ := integral_nonneg fun _ => norm_nonneg _
  have hv' : 0 ≤ ∫ y, ‖v y‖ := integral_nonneg fun _ => norm_nonneg _
  have H {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
      (hl : ∀ z, ‖L z‖ ≤ A) (hn : ∀ y, ‖N y‖ ≤ B) (hK : ∀ z y, ‖K z y‖ ≤ C) :
      ‖term L N K q v‖ ≤ B * (U*V * (A * (U*Q * C))) := by
    refine (ordinary hq.space hv.space ha hc hl hn hK).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul hv.physical
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq.physical hc) ha)
      (by positivity) (hv'.trans hv.physical)) hb
  rcases hs with h|h|h
  · exact (H hg hu hu (hm.1 h) hk.right hk.middle).trans_eq (by ring)
  · exact (H hu hu hg hk.left hk.right (hm.2.1 h)).trans_eq (by ring)
  · exact (H hu hg hu hk.left (hm.2.2 h) hk.middle).trans_eq (by ring)

theorem bound {L N q v : Field} {K : Kernel} {U G Q V S : ℝ}
    (hu : 0 ≤ U) (hg : 0 ≤ G) (hq : Mass q S U G Q) (hv : Mass v S U G V)
    (hk : KernelBounds L N K U) {Ψ : Fin 3 → Flow} {t : Times} {w : Ends} {r h ρ : ℝ}
    (hm : MissBounds L N K Ψ t w r G) (p : Spectra L N K U h ρ w)
    (hs : misses Ψ t w r ∨
      (∀ ξ η, box h ρ (w 1).2 ξ → box h ρ (w 2).2 η → S ≤ ‖ξ-η‖) ∨
      (∀ ξ η, box h ρ (w 3).2 ξ → box h ρ (w 5).2 η → S ≤ ‖ξ+η‖)) :
    ‖term L N K q v‖ ≤ U^4 * G * Q * V := by
  have H {f g : Field} {A B : ℝ} (hf : Mass f S U G A) (hg' : Mass g S U G B) :
      U*((∫ x, ‖f x‖)*(U*(U*∫ ξ in P1Tail.exterior S, ‖𝓕 g ξ‖))) ≤ U^4 * G * A * B := by
    have hi : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
    have hj : 0 ≤ ∫ ξ in P1Tail.exterior S, ‖𝓕 g ξ‖ := integral_nonneg fun _ => norm_nonneg _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hf.physical
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg'.tail hu) hu)
      (by positivity) (hi.trans hf.physical)) hu).trans_eq ?_
    ring
  rcases hs with hmiss|hsep|hsep
  · exact missed hu hg hq hv hk hm hmiss
  · rw [p.left]
    refine (separated_difference hq.space hq.spectrum hv.space p.ia p.ib p.middleZ
      hu hu p.ampA hk.right p.ampB (S:=S) ?_).trans ((H hv hq).trans_eq (by ring))
    exact fun y ξ η hξ hη => hsep ξ η (p.first ξ hξ) (p.second y η hη)
  · refine (separated_sum hq.space hv.space hv.spectrum p.ic p.id p.right p.middleY
      hu hu hu hu p.ampC hk.left p.ampD hk.right hk.middle
      hk.measL hk.measN hk.measK (S:=S) ?_).trans (H hq hv)
    intro z ξ η hξ hη
    rw [add_comm]
    exact hsep η ξ (p.third z η hη) (p.fourth ξ hξ)

#print axioms missed
#print axioms bound
end Helmholtz.P1S4Triple
end
