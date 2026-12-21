import HourAEquation

/-!
Exterior division and the first a priori estimate. The unknown
high-frequency part of n f is split as n times the high part of f
and an actual commutator. Only the former is absorbed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.Nontrapping.EscapeGraph (scaled)
open scoped SchwartzMap

variable {f g d e : Function2} {n : Plane → ℝ} {A B C h E P Q : ℝ} {K : 𝓢(Plane,ℂ)}

def modulus (f : Function2) : Function2 := fun ξ => (‖f ξ‖:ℂ)

theorem modulus_cont (hf : Continuous f) : Continuous (modulus f) :=
  Complex.continuous_ofReal.comp hf.norm

theorem Size.modulus_size (hc : Continuous f) (hf : Size f A) : Size (modulus f) A :=
  hf.mono (modulus_cont hc) (fun ξ => by rw [modulus,Complex.norm_of_nonneg (norm_nonneg _)])

theorem Size.majorize {t : Function2} (hf : Size f A) (hg : Size g B)
    (hfc : Continuous f) (hgc : Continuous g) (hc : Continuous t)
    (ht : ∀ ξ, ‖t ξ‖ ≤ ‖f ξ‖+‖g ξ‖) : Size t (A+B) := by
  refine ((hf.modulus_size hfc).add (hg.modulus_size hgc)).mono ((show Continuous t from hc)) ?_
  intro ξ
  rw [Pi.add_apply,modulus,modulus,← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]
  exact ht _

theorem Size.pair {s t : Function2} (hf : Size f A) (hg : Size g B)
    (hs : Continuous s) (ht : Continuous t)
    (ha : 0 ≤ P) (hb : 0 ≤ Q)
    (he : ∀ ξ, ‖s ξ‖ ≤ P*‖f ξ‖) (he' : ∀ ξ, ‖t ξ‖ ≤ Q*‖g ξ‖) :
    Size (s+t) (P*A+Q*B) :=
  (hf.scale hs ha he).add (hg.scale ht hb he')

theorem Size.by_four {u v z : Function2} (hf : Size f A) (hg : Size g B)
    (hu : Size u C) (hv : Size v E)
    (hfc : Continuous f) (hgc : Continuous g) (huc : Continuous u) (hvc : Continuous v)
    (hz : Continuous z) {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (he : ∀ ξ, ‖z ξ‖ ≤ x*‖f ξ‖ + y*‖g ξ‖ + w*(‖u ξ‖+‖v ξ‖)) :
    Size z (x*A+y*B+w*(C+E)) := by
  let p : Function2 := fun ξ => ((x*‖f ξ‖+y*‖g ξ‖:ℝ):ℂ)
  let q : Function2 := fun ξ => ((w*(‖u ξ‖+‖v ξ‖):ℝ):ℂ)
  have hp : Continuous p := Complex.continuous_ofReal.comp ((continuous_const.mul hfc.norm).add (continuous_const.mul hgc.norm))
  have hq : Continuous q := Complex.continuous_ofReal.comp (continuous_const.mul (huc.norm.add hvc.norm))
  have hp' : Size p (x*A+y*B) := by
    have h₁ : Size (fun ξ => ((x*‖f ξ‖:ℝ):ℂ)) (x*A) := hf.scale
      (Complex.continuous_ofReal.comp (continuous_const.mul hfc.norm)) hx (fun ξ => by rw [Complex.norm_of_nonneg (by positivity)])
    have h₂ : Size (fun ξ => ((y*‖g ξ‖:ℝ):ℂ)) (y*B) := hg.scale
      (Complex.continuous_ofReal.comp (continuous_const.mul hgc.norm)) hy (fun ξ => by rw [Complex.norm_of_nonneg (by positivity)])
    simpa only [p,Complex.ofReal_add,Pi.add_def] using h₁.add h₂
  have hq' : Size q (w*(C+E)) := by
    refine ((hu.modulus_size huc).add (hv.modulus_size hvc)).scale hq hw ?_
    intro ξ
    dsimp only [q]
    rw [Complex.norm_of_nonneg (by positivity),Pi.add_apply,modulus,modulus,
      ← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]
  refine hp'.majorize hq' hp hq hz ?_
  intro ξ
  dsimp only [p,q]
  rw [Complex.norm_of_nonneg (by positivity),Complex.norm_of_nonneg (by positivity)]
  exact he ξ

def derivative (K : 𝓢(Plane,ℂ)) (h : ℝ) (f : Function2) (j : ℕ) (ξ : Plane) :=
  (‖scaled h ξ‖^j:ℝ) • 𝓕 (high K h f) ξ

theorem derivative_cont (hf : Regular f) (K : 𝓢(Plane,ℂ)) (h : ℝ) (j : ℕ) :
    Continuous (derivative K h f j) :=
  ((show Continuous (scaled h) by unfold scaled; fun_prop).norm.pow _).smul
    (hf.high_mem K h).fourier

theorem derivative_norm (K : 𝓢(Plane,ℂ)) (h : ℝ) (f : Function2) (j : ℕ) (ξ : Plane) :
    ‖derivative K h f j ξ‖ = ‖scaled h ξ‖^j * ‖𝓕 (high K h f) ξ‖ := by
  rw [derivative,norm_smul,Real.norm_of_nonneg (by positivity)]

theorem lower_order (hk : FrequencyCut K B) (hb : 1 ≤ B) (hf : Regular f)
    (hs : Size (derivative K h f 2) A) :
    Size (derivative K h f 1) A ∧ Size (high K h f) (B⁻¹^2*A) := by
  have hp := zero_lt_one.trans_le hb
  constructor
  · refine hs.mono (derivative_cont hf K h 1) ?_
    intro ξ
    rw [derivative_norm,derivative_norm,pow_one]
    by_cases hx : ‖scaled h ξ‖ ≤ B
    · simp [high_fft hf,symbol_zero hk hx]
    · exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  · apply Size.back _ (hf.high_mem K h)
    refine hs.scale (hf.high_mem K h).fourier (sq_nonneg _) ?_
    intro ξ
    rw [derivative_norm,← mul_assoc]
    by_cases hx : ‖scaled h ξ‖ ≤ B
    · simp [high_fft hf,symbol_zero hk hx]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [← mul_pow]
    exact one_le_pow₀ (by rw [← div_eq_inv_mul]; exact (one_le_div hp).mpr (le_of_not_ge hx))

theorem lower_value (hk : FrequencyCut K B) (hb : 1 ≤ B) (hf : Regular f)
    (hs : Size (derivative K h f 2) A) : Size (high K h f) A :=
  (lower_order hk hb hf hs).2.enlarge (mul_le_of_le_one_left hs.nonneg
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb)))

theorem tail_of_derivative (hf : Regular f) (hk : FrequencyCut K B)
    (hs : Size (derivative K h f 2) A) :
    Integrable (fun ξ => tail (2*B) h f ξ ^ 2) ∧ (∫ ξ, tail (2*B) h f ξ ^ 2) ≤ A^2 := by
  have hm : Measurable (tail (2*B) h f) := by
    have hc := hf.fourier
    unfold tail scaled
    exact Measurable.ite (by measurability) (by fun_prop) measurable_const
  have he (ξ) : tail (2*B) h f ξ ^ 2 ≤ ‖derivative K h f 2 ξ‖^2 := by
    rw [tail,derivative_norm,high_fft hf]
    split_ifs with hξ
    · simp [symbol_one hk hξ]
    · simp [sq_nonneg]
  have hi := hs.square.1.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall he)
  exact ⟨hi,(integral_mono hi hs.square.1 he).trans hs.square.2⟩

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
