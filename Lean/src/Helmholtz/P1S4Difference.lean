import Helmholtz.P1S4Representation

/-! Lemma 4.4, C. Justify subtraction of the two integrated
kernels directly from their separate operator representations. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1ShortJoin Helmholtz.P1Short
namespace Helmholtz.P1S4Representation

def time_measurable (D : Term) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, Measurable (D h x y)

theorem time_integrability {D : Term} (hd : rapid D) (hm : time_measurable D) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, Integrable (D h x y) := by
  obtain ⟨B,hb,h₁⟩ := hd 2
  filter_upwards [h₁,hm] with h hh h₂ x y
  apply (time_integrable.const_mul B).mono' (h₂ x y).aestronglyMeasurable
  filter_upwards with s
  have h₃ : 1+‖s‖ ≤ 1+‖s‖+‖h⁻¹ • (x-y)‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine (hh x y s).trans (mul_le_mul_of_nonneg_left ?_ hb.le)
  unfold weightT
  simpa only [Nat.cast_ofNat] using
    Real.rpow_le_rpow_of_nonpos (by positivity) h₃ (by norm_num : -(2:ℝ) ≤ 0)

theorem subtract {A B : Op} {K H : Plane × Plane → ℂ}
    (hA : Represents A K) (hB : Represents B H) :
    Represents (A-B) (K-H) := by
  intro f hf
  filter_upwards [hA f hf,hB f hf,Lp.coeFn_sub (A f) (B f)] with x ha hb he
  have hfun : (fun y => (K-H) (x,y) * f y) =
      (fun y => K (x,y) * f y) - fun y => H (x,y) * f y := by
    funext y
    simp [sub_mul]
  rw [hfun]
  refine ⟨ha.1.sub hb.1,?_⟩
  change (A f - B f) x = ∫ y, K (x,y)*f y - H (x,y)*f y
  rw [he,Pi.sub_apply,ha.2,hb.2,integral_sub ha.1 hb.1]

theorem difference {D E : Term} {A B : ℝ → Op} (hD : represented D A)
    (hE : represented E B) (hd : rapid D) (he : rapid E)
    (hm : time_measurable D) (hn : time_measurable E) :
    represented (fun h x y t => D h x y t - E h x y t) (fun h => A h - B h) := by
  filter_upwards [hD,hE,time_integrability hd hm,time_integrability he hn] with h h₁ h₂ h₃ h₄
  have heq : integrated (fun h x y t => D h x y t - E h x y t) h = integrated D h - integrated E h := by
    funext p
    simp only [integrated,Pi.sub_apply,integral_sub (h₃ p.1 p.2) (h₄ p.1 p.2),mul_sub]
  rw [heq]
  exact ⟨h₁.1.sub h₂.1,subtract h₁.2 h₂.2⟩

open Helmholtz.ShortSymbol Helmholtz.P1S4Radial Helmholtz.P1S4Wave
open scoped ContDiff

theorem lead_measurable {b : Symbol} {χ : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ (Function.uncurry b)) (hχ : ContDiff ℝ ∞ χ)
    (m : ℝ) (x z : Plane) : Measurable (lead b χ m x z) := by
  have hc : Continuous (fun p : ℝ × Plane => phase p.1 (‖p.2‖^2/m) * factor b χ m x z p.2) := by
    refine Continuous.mul ?_ ((factor_smooth hb hχ m x z).continuous.comp continuous_snd)
    unfold phase
    fun_prop
  exact measurable_const.mul (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem frozen_measurable {b d : Symbol} {χ : ℝ → ℝ} {l R c : ℝ}
    (h : P1S4Regular.Cutoffs b d χ l R c) (m n : ℝ → Plane → ℝ) (L : Plane → ℂ) :
    time_measurable (frozen m n b d χ L) := by
  filter_upwards with t x y
  have h₁ := lead_measurable h.bSmooth h.χSmooth (m t x) x (t⁻¹ • (x-y))
  have h₂ := lead_measurable h.dSmooth h.χSmooth (n t x) x (t⁻¹ • (x-y))
  exact (h₁.mul measurable_const).mul ((h₂.comp measurable_neg).mul measurable_const)

#print axioms time_integrability
#print axioms subtract
#print axioms difference
#print axioms lead_measurable
#print axioms frozen_measurable
end Helmholtz.P1S4Representation
end
