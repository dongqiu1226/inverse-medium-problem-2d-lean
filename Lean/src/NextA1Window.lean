import NextA1Unmask

/-!
The restricted operator in §4.4. The time window is supported in
physical time |t| ≤ 2π τ. The internal profile theorem is applied in
cyclic time |s| ≤ τ. Its principal part has the squared spatial mask.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set Filter MeasureTheory LongChain
open scoped Topology ContDiff Real
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (plateau footprint cyclic cyclic_cont cyclic_compact cyclic_bound)
open Helmholtz.ShortSymbol (Symbol principal UniformDerivatives)
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.P1S4Actual (quantization restricted integralOp Pure)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.WFA3 (LocalShort)
open EscapeGraph (integralRep)

variable {h C ρ r R c τ : ℝ} {l : Plane → ℝ}
  {b d : Symbol} {m n : ℝ → Plane → ℝ} {χ a : ℝ → ℝ}

def restrictedOp (m n : ℝ → Plane → ℝ) (b d : Symbol) (χ a : ℝ → ℝ)
    (l : Plane → ℝ) (h : ℝ) : Op :=
  integralOp (restricted m n b d χ (fun y => (l y:ℂ)) (cyclic a)) h

theorem short_data (hb : Pure b) (hd : Pure d)
    (loc : LocalShort m n χ b d τ) (hl : plateau l (7/4) 2)
    (ha : ContDiff ℝ 1 a) (hz : a 0 = 1) (ht : ∀ t, a t ≠ 0 → |t| ≤ 2*π*τ) :
    let p := fun h => principal (m h) (n h) b d χ
    UniformDerivatives p ∧
    (∃ K : Set (Plane × Plane), IsCompact K ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ζ : Plane, (x,ζ) ∉ K → p h x ζ = 0) ∧
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ‖restrictedOp m n b d χ a l h - quantization (maskSq l) h (p h)‖ ≤ D*h^(3/4:ℝ) := by
  have hτ (s : ℝ) (h : cyclic a s ≠ 0) : |s| ≤ τ := by
    have hh := cyclic_bound ht s h
    rwa [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π ≠ 0)] at hh
  have g := loc b d hb hd (fun y => (l y:ℂ))
    (Complex.continuous_ofReal.comp hl.1.continuous) (mask_compact hl)
    (cyclic a) (cyclic_cont ha) (cyclic_compact ht) (by simp [cyclic,hz]) hτ
  exact ⟨g.2.1,g.2.2.1,g.2.2.2.2 (3/4) (by norm_num) (by norm_num)⟩

theorem small_power (hh : 0 < h) (hu : h ≤ 1) : h ≤ h^(3/4:ℝ) := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num : (3/4:ℝ) ≤ 1)

theorem approx_symbol (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ r R c)
    (hb : Pure b) (hd : Pure d) (loc : LocalShort m n χ b d τ)
    (hl : plateau l (7/4) 2) (hρ : ρ < 7/4) (hs : ∀ x ∈ footprint b, ‖x‖ ≤ ρ)
    (ha : ContDiff ℝ 1 a) (hz : a 0 = 1) (ht : ∀ t, a t ≠ 0 → |t| ≤ 2*π*τ)
    (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E : Envelope h C,
      let K := symbolKernel (principal (m h) (n h) b d χ) h
      Continuous (Function.uncurry K) →
      (∀ x y, ‖K x y‖ ≤ E.p (x-y)) →
      ∃ Q : Op, integralRep Q K ∧
        ‖restrictedOp m n b d χ a l h - Q‖ ≤ D*h^(3/4:ℝ) := by
  obtain ⟨D,hD,he⟩ := (short_data hb hd loc hl ha hz ht).2.2
  have hu : 0 < 7/4-ρ := sub_pos.mpr hρ
  refine ⟨D+(7/4-ρ)⁻¹*C,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),he,principal_unmask hm hn hw hl hρ hs hc]
    with s hh hs he hu
  intro E K hk hp
  obtain ⟨Q,hq,hb⟩ := hu E hk hp
  refine ⟨Q,hq,?_⟩
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he (hb.trans (mul_le_mul_of_nonneg_left
      (small_power hh (show s < 1 from hs).le) (by positivity))))

end Helmholtz.Nontrapping.ShellGain.Early
end
