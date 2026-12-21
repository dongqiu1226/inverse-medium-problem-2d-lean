import NextA3Miss
import ScRetainedBox

/-! A radius independent of the incoming windows. Add a reciprocal
size term to the strict compactness test to bound both incident momenta.
All parameters are chosen at the reference medium and persist under
independent perturbations of the two coefficients. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


variable {m f : Fn} {Z : Set Phase} {C ρ E c τ T d : ℝ}

theorem pair_window (hf : CompleteFlow m) (hd : Differentiable ℝ m)
    (hb : Bounds m C) (hflat : flatOutside m ρ) (hk : IsCompact Z)
    (he : ∀ z ∈ Z, E ≤ sampledEnergy m z) (hp : 0 < E) (hc : 0 < c)
    (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x) (hcf : Continuous f)
    (hτ : 0 < τ) (T : ℝ) :
    let γ := orderGap c C E τ
    0 < γ ∧ ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Z, ∀ t : ℝ, τ ≤ |t| → |t| ≤ T →
      ∀ L R, paired m d x t L R → dist L.1 R.1 < d → ‖R.1‖ ≤ ρ →
      f x.1 + 3*γ ≤ f L.1 ∧ f x.1 + 3*γ ≤ f R.1 ∧
      d ≤ ‖L.2 + R.2‖ ∧ d ≤ angularDistance L.2 R.2 ∧
      ‖L.2‖ ≤ d⁻¹ ∧ ‖R.2‖ ≤ d⁻¹ := by
  let γ := orderGap c C E τ
  have hC := zero_lt_one.trans_le hb.one
  have hg : 0 < γ := by unfold γ orderGap; positivity
  have hs : IsCompact (longEvents Z τ T) :=
    (hk.prod (isCompact_Icc.union isCompact_Icc)).image (by fun_prop)
  have hF : Continuous (longTest f ρ γ) := by unfold Fn at f; unfold longTest angularDistance; fun_prop
  let mass : Flight × Phase × Phase → ℝ := fun p ↦ 1 + ‖p.2.1.2‖ + ‖p.2.2.2‖
  have hm : Continuous mass := by unfold mass; fun_prop
  have hmp (p) : 0 < mass p := by unfold mass; positivity
  have htest := hF.min (hm.inv₀ (fun p => (hmp p).ne'))
  obtain ⟨d,hp',hu⟩ := robust_test hf hs _ htest
    (fun q hq z hz hi ↦ lt_min (long_positive hf hd hb hflat he hp hc hv hτ hq hz hi)
      (inv_pos.mpr (hmp _)))
  change 0 < γ ∧ _
  refine ⟨hg,d,hp',?_⟩
  intro x hx t ht hT L R h hLR hR
  have hm0 : (x,-t,0,t) ∈ longEvents Z τ T := by
    refine ⟨(x,t),⟨hx,?_⟩,rfl⟩
    rcases abs_le.mp hT with ⟨hl,hr⟩
    rcases le_total t 0 with hn | hn
    · rw [abs_of_nonpos hn] at ht
      exact Or.inl ⟨hl,by linarith⟩
    · rw [abs_of_nonneg hn] at ht
      exact Or.inr ⟨ht,hr⟩
  obtain ⟨a,b,u,v,ha,hb',hda,hdb,hu',hv',hi,hj,hl,hr⟩ := h
  have hshift : actual a (fun s ↦ u (-t+s)) := shift_solution hu' (-t)
  have hbq : broken m d (x,-t,0,t) L R :=
    ⟨a,b,a,u,v,fun s ↦ u (-t+s),ha,hb',ha,hda,hdb,hda,hu',hv',hshift,
      hi,hj,by simpa using hp'.le,by simpa using hl,hr⟩
  obtain ⟨hh,hsz⟩ := le_min_iff.mp (hu _ hm0 L R hbq)
  have hsz' : 1 + ‖L.2‖ + ‖R.2‖ ≤ d⁻¹ := by
    change d ≤ (1 + ‖L.2‖ + ‖R.2‖)⁻¹ at hsz
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm] at hsz
    rw [← one_div, le_div_iff₀ hp']
    exact hsz
  simp only [longTest] at hh
  have hsmall : max (dist L.1 R.1) (‖R.1‖-ρ) < d :=
    max_lt hLR ((sub_nonpos.mpr hR).trans_lt hp')
  have hgood := (le_max_iff.mp hh).resolve_left hsmall.not_ge
  obtain ⟨h1,h2⟩ := le_min_iff.mp hgood
  obtain ⟨h3,h4⟩ := le_min_iff.mp h1
  exact ⟨by linarith,by linarith,(le_min_iff.mp h2).1,(le_min_iff.mp h2).2,
    by linarith [norm_nonneg R.2],by linarith [norm_nonneg L.2]⟩

def lower (d : ℝ) := d/(2*d⁻¹)

theorem lower_pos (hd : 0 < d) : 0 < lower d := by unfold lower; positivity

theorem lower_pair {p q : Plane} (hd : 0 < d) (hp : ‖p‖ ≤ d⁻¹) (hq : ‖q‖ ≤ d⁻¹)
    (hang : d ≤ angularDistance p q) : lower d ≤ ‖p‖ ∧ lower d ≤ ‖q‖ := by
  have h := hang.trans (norm_add_le _ _)
  simp only [norm_smul, Real.norm_eq_abs, abs_norm] at h
  unfold lower
  constructor <;> rw [div_le_iff₀ (by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_left hq (norm_nonneg p)]
  · nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg q)]

open Helmholtz.P1S4Actual (near)
open Helmholtz.ShortSymbol (Symbol)

structure Window (m f : Fn) (Z : Set Phase) (ρ τ T d γ s : ℝ) : Prop where
  radius : 0 < d
  gap : 0 < γ
  small : 0 < s
  size : 8*s ≤ d
  box : 6*s ≤ boxMargin (lower d) d⁻¹ d
  variation : ∀ x y : Plane, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → dist x y ≤ 2*s →
    |f x - f y| < γ/2
  test : ∀ x ∈ Z, ∀ t : ℝ, τ ≤ |t| → |t| ≤ T →
    ∀ L R, paired m d x t L R → dist L.1 R.1 < d → ‖R.1‖ ≤ ρ →
    f x.1 + 3*γ ≤ f L.1 ∧ f x.1 + 3*γ ≤ f R.1 ∧
    d ≤ ‖L.2+R.2‖ ∧ d ≤ angularDistance L.2 R.2 ∧ ‖L.2‖ ≤ d⁻¹ ∧ ‖R.2‖ ≤ d⁻¹

theorem window (hf : CompleteFlow m) (hd : ContDiff ℝ 1 m)
    (hb : Bounds m C) (hflat : flatOutside m ρ) (hk : IsCompact Z)
    (he : ∀ z ∈ Z, E ≤ sampledEnergy m z) (hp : 0 < E) (hc : 0 < c)
    (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x) (hcf : Continuous f)
    (hτ : 0 < τ) (T : ℝ) :
    ∃ d s : ℝ, Window m f Z ρ τ T d (orderGap c C E τ) s := by
  obtain ⟨hg,d,hd',ht⟩ := pair_window hf (hd.differentiable one_ne_zero) hb hflat hk he hp hc hv hcf hτ T
  obtain ⟨u,hu,hw⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:Plane) ρ).uniformContinuousOn_of_continuous hcf.continuousOn)
    _ (half_pos hg)
  have hm := margin_positive (lower_pos hd') (inv_pos.mpr hd') hd'
  let s := min (min (d/8) (boxMargin (lower d) d⁻¹ d / 6)) (u/4)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ d/8 := (min_le_left _ _).trans (min_le_left _ _)
  have hs'' : s ≤ boxMargin (lower d) d⁻¹ d / 6 :=
    (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨d,s,hd',hg,hs,by linarith,by linarith,?_,ht⟩
  intro x y hx hy hxy
  have hsu : s ≤ u/4 := min_le_right _ _
  simpa only [Real.dist_eq] using hw x
    (by simpa [Metric.mem_closedBall] using hx) y
    (by simpa [Metric.mem_closedBall] using hy) (by linarith : dist x y < u)

end Helmholtz.Nontrapping.ShellGain.Late
end
