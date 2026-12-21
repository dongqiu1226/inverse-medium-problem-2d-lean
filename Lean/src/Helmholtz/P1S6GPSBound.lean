import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Lemma 6.3, lines 2281–2295, 2513–2555. Class C. The volume response is the actual inverse, not an arbitrary family. The quadratic bound is the classical Graham–Pembery–Spence (1.9)–(1.10) on the disk of radius 5 for μ₁=1, μ₂=1/8, d=2. -/
noncomputable section
open ContinuousLinearMap
namespace Helmholtz.Instability.P1HS

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {t : ℝ} {F V : X →L[ℂ] X}

def SourceBound (t : ℝ) (F V : X →L[ℂ] X) :=
  ∀ f y, y = F (f + V y) →
    (1/8:ℝ)*t^2*‖y‖^2 ≤ 4*(25 + 8*(5+t/2)^2)*‖f‖^2

def volumeInverse (F V : X →L[ℂ] X) :=
  (1 - F ∘L V).inverse ∘L F

omit [CompleteSpace X] in
theorem SourceBound.estimate (hb : SourceBound t F V) (ht : 0 < t) (ht' : t ≤ 1)
    {f y : X} (he : y = F (f + V y)) : ‖y‖ ≤ 93*t⁻¹*‖f‖ := by
  have h := hb f y he
  have hs : 4*(25+8*(5+t/2)^2) ≤ (93:ℝ)^2/8 := by nlinarith
  have hz := h.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖f‖))
  have hk : t * ‖y‖ ≤ 93*‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hz]
  rw [← div_eq_mul_inv,div_mul_eq_mul_div]
  exact (le_div_iff₀' ht).mpr hk

omit [CompleteSpace X] in
theorem SourceBound.unique (hb : SourceBound t F V) (ht : 0 < t) (ht' : t ≤ 1)
    (y : X) (he : y = F (V y)) : y = 0 := by
  have h := hb.estimate ht ht' (f:=0) (y:=y) (by rw [zero_add]; exact he)
  simpa using h

theorem volume_invertible (hb : SourceBound t F V) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : ∀ f, ∃ y, y = F (f + V y)) : (1 - F ∘L V).IsInvertible := by
  let T := 1 - F ∘L V
  have hk : T.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    change y - F (V y) = 0 at hy
    exact hb.unique ht ht' y (sub_eq_zero.mp hy)
  have hr : T.range = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := hs (V x)
    refine ⟨x+y,?_⟩
    change x+y - F (V (x+y)) = x
    rw [map_add V,← hy,add_sub_cancel_right]
  exact ⟨ContinuousLinearEquiv.ofBijective T hk hr, rfl⟩

theorem volume_spec (hb : SourceBound t F V) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : ∀ f, ∃ y, y = F (f + V y)) :
    (∀ f, volumeInverse F V f = F (f + V (volumeInverse F V f))) ∧
      ‖volumeInverse F V‖ ≤ 93*t⁻¹ := by
  have he (f : X) : volumeInverse F V f = F (f + V (volumeInverse F V f)) := by
    have h := (volume_invertible hb ht ht' hs).self_apply_inverse (F f)
    change volumeInverse F V f - F (V (volumeInverse F V f)) = F f at h
    rw [map_add F]
    exact sub_eq_iff_eq_add.mp h
  exact ⟨he,opNorm_le_bound _ (by positivity) fun f => hb.estimate ht ht' (he f)⟩

#print axioms volumeInverse
#print axioms SourceBound.estimate
#print axioms SourceBound.unique
#print axioms volume_invertible
#print axioms volume_spec
end Helmholtz.Instability.P1HS

