import Helmholtz.P1S4Link

/-! Lemma 4.4, C. Assemble the short-time statement using the
true frozen Fourier integral. The analytic inputs remaining here
concern the variable-coefficient kernels and their freezing errors.
The last theorem does not assume any estimate or representation
for the difference operator. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.ShortSymbol Helmholtz.P1S4Wave Helmholtz.P1S4Quantize
open Helmholtz.P1S4Regular Helmholtz.P1ShortJoin Helmholtz.P1S4Representation
namespace Helmholtz.P1S4Short

theorem bounded_cutoff {X : Type} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E]
    {f : X → E} (hk : HasCompactSupport f) (hc : Continuous f) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B,hB⟩ := hk.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x
  by_cases h : f x = 0
  · rw [h,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · exact (hB x (subset_tsupport _ h)).trans (le_max_right _ _)

theorem time_cutoff {ω : ℝ → ℂ} (hω : ContDiff ℝ 1 ω)
    (hk : HasCompactSupport ω) (hzero : ω 0 = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h > 0, ∀ t : ℝ, ‖ω (h*t)-1‖ ≤ B*h*‖t‖ := by
  obtain ⟨B,hb,hB⟩ := bounded_cutoff (hk.fderiv ℝ) (hω.continuous_fderiv one_ne_zero)
  refine ⟨B,hb.le,?_⟩
  intro h hh t
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hω.differentiable one_ne_zero x) (fun x _ => hB x)
    (mem_univ (0:ℝ)) (mem_univ (h*t))
  rwa [hzero,sub_zero,norm_mul,Real.norm_of_nonneg hh.le,← mul_assoc] at h

def cut (ω : ℝ → ℂ) (u v : Term) : Term :=
  fun h x y t => ω (h*t) * (u h x y t * v h x y t)

def close (u v : Term) : Prop :=
  ∃ F : ℝ, 0 < F ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t,
    ‖u h x y t - v h x y t‖ ≤ F*h*(1+‖t‖)^2

def bounded (u : Term) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t, ‖u h x y t‖ ≤ B

theorem short {m n : ℝ → Plane → ℝ} {b d : Symbol} {χ : ℝ → ℝ} {L : Plane → ℂ}
    {l R c : ℝ} {ω : ℝ → ℂ}
    (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ l R c)
    (hl : Continuous L) (hlk : HasCompactSupport L)
    (hω : ContDiff ℝ 1 ω) (hωk : HasCompactSupport ω) (hzero : ω 0 = 1)
    (TBC TBI : ℝ → Op) (Q : ℝ → Symbol → Op)
    (hq : ∀ᶠ h in 𝓝[>] (0:ℝ), Quantized (principal (m h) (n h) b d χ) h
      (fun y => L y ^ 2) (Q h (principal (m h) (n h) b d χ)))
    (D u v : Term) (hD : rapid D) (hT : represented D TBC)
    (hr : rapid (cut ω u v)) (hs : represented (cut ω u v) TBI)
    (ht : time_measurable (cut ω u v))
    (hu : bounded u) (hv : bounded v)
    (h₁ : close u (left m b χ L)) (h₂ : close v (right n d χ L)) :
    ShortGoal m n b d χ TBC TBI Q := by
  obtain ⟨Λ,hΛ,hL⟩ := bounded_cutoff hlk hl
  obtain ⟨M,hM,h₃⟩ := left_bound hm hw hΛ hL
  obtain ⟨U,_,h₄⟩ := hu
  obtain ⟨V,_,h₅⟩ := hv
  obtain ⟨A,hA,h₆⟩ := h₁
  obtain ⟨B,_,h₇⟩ := h₂
  obtain ⟨W,hW,h₈⟩ := time_cutoff hω hωk hzero
  let F := max A B
  let P := max (max U V) M
  have hf : 0 < F := hA.trans_le (le_max_left _ _)
  have hp : 0 < P := hM.trans_le (le_max_right _ _)
  have hdiff := comparison hm hn hw hl.measurable hΛ hL
    (Q := fun h => Q h (principal (m h) (n h) b d χ)) hq hr hs ht
  refine P1S4Symbol.goal hm hn hw TBC TBI Q D u v (left m b χ L) (right n d χ L) ω
    hD hT hr (frozen_decay hm hn hw hΛ hL) hdiff hf hp hW ?_ h₈
  filter_upwards [self_mem_nhdsWithin,h₃,h₄,h₅,h₆,h₇] with t ht h₉ h₁₀ h₁₁ h₁₂ h₁₃ x y s
  have ht' : 0 < t := ht
  refine ⟨(h₁₀ x y s).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (h₁₁ x y s).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (h₉ x y s).trans (le_max_right _ _),(h₁₂ x y s).trans ?_,(h₁₃ x y s).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht'.le) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht'.le) (sq_nonneg _)

#print axioms bounded_cutoff
#print axioms time_cutoff
#print axioms short
end Helmholtz.P1S4Short
end
