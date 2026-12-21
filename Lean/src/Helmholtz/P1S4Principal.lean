import Helmholtz.P1S4Angle

/-! Lemma 4.4, C. A fixed-interval representation of the original
Hausdorff integral, including coincident coefficients and ζ=0. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.ShortSymbol
open Helmholtz.P1S4Regular
namespace Helmholtz.P1S4Circle

variable {m n : Plane → ℝ} {x ζ : Plane} {b d : Symbol} {χ : ℝ → ℝ}
  {l R c A : ℝ}

theorem principal_angle (w : Window b d χ l R c A) (hR : 0 < R)
    (hm : 0 < m x) (hn : 0 < n x) (ζ : Plane) :
    principal m n b d χ x ζ = ((2*Real.pi)^2)⁻¹ *
      ∫ θ in Ioc (-Real.pi) Real.pi, amplitude b d χ (m x) (n x) x ζ θ := by
  let r := Real.sqrt (n x / m x)
  let a := (l*c)/R
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hn hm)
  have ht := mul_pos w.lower w.angle
  have ha := div_pos ht hR
  have hc : ∀ ξ, density m n b d χ x ζ ξ ≠ 0 →
      l*c ≤ ‖ζ‖ ∧ 0 < ‖ξ‖ ∧ ‖ξ‖ ≤ R := by
    intro ξ h
    obtain ⟨hb,hd⟩ := active (show ξ ∈ Function.support (density m n b d χ x ζ) from h)
    obtain ⟨hl,hu,hη,hg⟩ := w.annuli _ _ _ hb hd
    have hz := P1S4Coarea.avoid_zero w.lower w.angle hl hη hg
    rw [add_sub_cancel] at hz
    exact ⟨hz,w.lower.trans_le hl,hu⟩
  unfold principal
  congr 1
  by_cases hz : ζ = 0
  · have hlt : ‖ζ‖ < l*c := by simpa [hz] using ht
    have h₁ : density m n b d χ x ζ = 0 :=
      funext fun ξ => by
        change density m n b d χ x ζ ξ = 0
        by_contra h
        exact hlt.not_ge (hc ξ h).1
    have h₂ : amplitude b d χ (m x) (n x) x ζ = 0 :=
      funext fun θ => by
        change amplitude b d χ (m x) (n x) x ζ θ = 0
        by_contra h
        exact hlt.not_ge (active_angle w hR h).1
    simp [h₁,h₂]
  have hsub : param ζ r '' chart r a ⊆ common m n x ζ := by
    rintro _ ⟨θ,hθ,rfl⟩
    exact on_level hm hn ha hθ.1
  have hm' := (measurable_chart r a).image_of_continuousOn_injOn
    ((lip (ζ := ζ) (r := r) ha).continuousOn.mono inter_subset_left) (injective hz hr)
  rw [P1S4Arc.localize (measurable_common m n x ζ) hm' hsub ?_,
    integral_chart hz hr ha (w.measurable m n x ζ),
    P1S4Arc.localize measurableSet_Ioc (measurable_chart r a) inter_subset_right ?_]
  · apply setIntegral_congr_fun (measurable_chart r a)
    intro θ hθ
    have he := speed_jac hm hn hz ha hθ.1
    unfold amplitude density energy
    dsimp only
    rw [← he]
    ring
  · intro θ hθ h
    exact ⟨⟨⟨hθ.1.le,hθ.2⟩,(active_angle w hR h).2⟩,hθ⟩
  · intro ξ hξ h
    obtain ⟨hz',hl,hu⟩ := hc ξ h
    exact image_strict hm hn hξ hl hu ht hz'

#print axioms principal_angle
end Helmholtz.P1S4Circle
end
