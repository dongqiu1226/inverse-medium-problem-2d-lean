import GeArcRescale

/-!
Lemma 5.6, lines 1749–1757. Classification C.
The sign of the second derivative may be either sign. The bound is
uniform in the physical width ρ and all k with kρ ≥ 1.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M E R r : ℝ}

theorem physical_uniform (hF : FresnelLimit) (hb : 0 < b)
    (hm : 0 ≤ M) (hE : 0 ≤ E) (hR : 1 ≤ R) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ κ k : ℝ, 1 ≤ |κ| → ∀ ρ ∈ Ioc (0:ℝ) R, |κ| = k*ρ →
      ∀ s : ℝ, s = ρ*Real.sqrt |κ| → ∀ p : Amp b,
      (1 ≤ s ∨ r ≤ ρ → Strong p M ρ) →
      (s < 1 → ρ < r → ∃ q : Amp b, Strong q M 1 ∧ Weak (p.sub q) M ρ) →
      ∀ f g : ℝ → ℂ, FirstC f g b →
      (∀ x ∈ sym b, ‖f x‖ ≤ M ∧ ‖g x‖ ≤ M) →
      ∀ u e : ℂ, ‖u‖ = 1 → ‖e‖ ≤ E*(1/|κ|^2 + 1/(k*|κ|)) →
      |‖measured κ k p f u e‖^2 - (2*Real.pi/|κ|)*(p.f 0)^2| ≤
        C*budget |κ| s k := by
  have hR₀ := zero_lt_one.trans_le hR
  have ht := le_mul_of_one_le_left hm hR
  obtain ⟨C,hc,h⟩ := transformed_estimate hF hb (hm.trans ht)
    (mul_nonneg hR₀.le hE) hR hr
  refine ⟨C,hc,?_⟩
  intro κ k hk ρ hρ hκ s he p hp hq f g hf hg u e hu h₁
  have hl := zero_lt_one.trans_le hk
  have hr₀ := hρ.1
  have hK : 0 < k := pos_of_mul_pos_left (hl.trans_eq hκ) hr₀.le
  have hh : 1 ≤ R*k := by
    rw [mul_comm]
    exact hk.trans (hκ.le.trans (mul_le_mul_of_nonneg_left hρ.2 hK.le))
  have hq' (hs : s < 1) (ht' : ρ < r) : ∃ q : Amp b,
      Strong q (R*M) 1 ∧ Weak (p.sub q) (R*M) ρ := by
    obtain ⟨q,h₂,h₃⟩ := hq hs ht'
    exact ⟨q,h₂.mono ht,h₃.mono hr₀.le ht⟩
  have hh' := h κ (R*k) hk hh ρ hρ s he p (fun ha ↦ (hp ha).mono ht) hq'
    (magnify R f) (magnify R g) (hf.magnify_both R)
    (fun x hx ↦ ⟨magnify_norm hR₀ (hg _ hx).1,magnify_norm hR₀ (hg _ hx).2⟩)
    u e hu (h₁.trans (error_rescale hR hK hl hE))
  rw [measured_rescale hR₀] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_left (budget_rescale hR hK hl s) hc.le)

#print axioms physical_uniform
end Helmholtz.Simple.FiniteMorse.RealArc
end
