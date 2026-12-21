import Helmholtz.P1S4Circle
import Helmholtz.P1S4Coarea

/-! Lemma 4.4, C. The Hausdorff integral defining the principal
symbol is well defined for every pair of positive, bounded media and
bounded Borel windows supported on separated annuli. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.ShortSymbol
open scoped ENNReal
namespace Helmholtz.P1S4Regular

structure Window (b d : Symbol) (χ : ℝ → ℝ) (l R c A : ℝ) : Prop where
  lower : 0 < l
  angle : 0 < c
  bound : 0 < A
  bMeas : ∀ x, Measurable (b x)
  dMeas : ∀ x, Measurable (d x)
  χMeas : Measurable χ
  bBound : ∀ x ξ, |b x ξ| ≤ A
  dBound : ∀ x ξ, |d x ξ| ≤ A
  χBound : ∀ s, |χ s| ≤ A
  annuli : ∀ x ξ η, b x ξ ≠ 0 → d x η ≠ 0 →
    l ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R ∧ l ≤ ‖η‖ ∧ c ≤ ‖P1S4Coarea.dir ξ + P1S4Coarea.dir η‖

variable {m n : Plane → ℝ} {b d : Symbol} {χ : ℝ → ℝ}
  {x ζ ξ : Plane} {l R c A D : ℝ}

theorem measurable_common (m n : Plane → ℝ) (x ζ : Plane) :
    MeasurableSet (common m n x ζ) := by
  exact (isClosed_eq (show Continuous (energy m x) by unfold energy; fun_prop)
    (show Continuous (fun ξ => energy n x (ζ-ξ)) by unfold energy; fun_prop)).measurableSet

theorem Window.measurable (w : Window b d χ l R c A) (m n : Plane → ℝ) (x ζ : Plane) :
    Measurable (density m n b d χ x ζ) := by
  have h₁ := w.bMeas x
  have h₂ := w.dMeas x
  have h₃ := w.χMeas
  unfold density energy jac velocity
  fun_prop

theorem active (h : ξ ∈ Function.support (density m n b d χ x ζ)) :
    b x ξ ≠ 0 ∧ d x (ζ-ξ) ≠ 0 := by
  change density m n b d χ x ζ ξ ≠ 0 at h
  constructor
  · exact fun he => h (by simp [density,he])
  · exact fun he => h (by simp [density,he])

theorem Window.finite (w : Window b d χ l R c A)
    (hm : 0 < m x) (hn : 0 < n x) (ζ : Plane) :
    Measure.hausdorffMeasure 1
      (common m n x ζ ∩ Function.support (density m n b d χ x ζ)) ≠ ∞ := by
  let s := common m n x ζ ∩ Function.support (density m n b d χ x ζ)
  rcases s.eq_empty_or_nonempty with h|⟨ξ,hξ⟩
  · change Measure.hausdorffMeasure 1 s ≠ ∞
    simp [h]
  obtain ⟨h₁,h₂⟩ := active hξ.2
  obtain ⟨hx,hR,-,-⟩ := w.annuli _ _ _ h₁ h₂
  have hp := (w.lower.trans_le hx).trans_le hR
  have ht := mul_pos w.lower w.angle
  let r := Real.sqrt (n x / m x)
  let a := (l*c)/R
  have hs : s ⊆ P1S4Circle.param ζ r '' P1S4Circle.good r a := by
    intro η hη
    obtain ⟨h₃,h₄⟩ := active hη.2
    obtain ⟨hy,hB,hz,hg⟩ := w.annuli _ _ _ h₃ h₄
    have h := P1S4Coarea.avoid_zero w.lower w.angle hy hz hg
    rw [add_sub_cancel] at h
    exact P1S4Circle.image hm hn hη.1 (w.lower.trans_le hy) hB ht h
  exact ne_top_of_le_ne_top (by finiteness)
    ((measure_mono hs).trans (P1S4Circle.length (div_pos ht hp)))

theorem Window.regular (w : Window b d χ l R c A)
    (hm : ∀ x, 0 < m x ∧ m x ≤ D) (hn : ∀ x, 0 < n x ∧ n x ≤ D) :
    RegularLevel m n b d χ := by
  have hp : 0 < D := (hm 0).1.trans_le (hm 0).2
  have ht := mul_pos w.lower w.angle
  have hj : 0 < 2*(l*c)/D := div_pos (mul_pos (by norm_num) ht) hp
  have hpos : ∀ x ζ, ∀ ξ ∈ common m n x ζ, b x ξ ≠ 0 → d x (ζ-ξ) ≠ 0 →
      2*(l*c)/D ≤ jac m n x ζ ξ := by
    intro x ζ ξ he hb hd
    obtain ⟨h₁,-,h₂,h₃⟩ := w.annuli _ _ _ hb hd
    exact P1S4Coarea.positive (hm _).1 (hn _).1 (hm _).2 (hn _).2
      w.lower w.angle h₁ h₂ h₃ he
  refine ⟨⟨_,hj,hpos⟩,?_⟩
  intro x ζ
  have hme := w.measurable m n x ζ
  apply IntegrableOn.of_inter_support (measurable_common m n x ζ)
  apply Measure.integrableOn_of_bounded (w.finite (hm x).1 (hn x).1 ζ)
    hme.aestronglyMeasurable (M := A*A*A*A/(2*(l*c)/D))
  filter_upwards [ae_restrict_mem
    ((measurable_common m n x ζ).inter hme.stronglyMeasurable.measurableSet_support)] with ξ hξ
  obtain ⟨hb,hd⟩ := active hξ.2
  have h := hpos x ζ ξ hξ.1 hb hd
  have hA := w.bound
  rw [Real.norm_eq_abs,density,abs_div,abs_mul,abs_mul,abs_mul,
    abs_of_pos (hj.trans_le h)]
  gcongr
  · apply w.bBound
  · apply w.dBound
  · apply w.χBound
  · apply w.χBound

#print axioms measurable_common
#print axioms Window.measurable
#print axioms active
#print axioms Window.finite
#print axioms Window.regular
end Helmholtz.P1S4Regular
end
