import CnMassWindow

/-!
Appendix A, lines 2773–2779. A point with z²≤1 controls the maximum at every scale α>0. The two choices α=1 and α=r² give, respectively, moment doubling and absorption of the curvature term.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def mass (w : ℝ) (z : ℝ → ℝ) := ∫ y in (0:ℝ)..1, w*(z y)^2
def diss (w : ℝ) (b : ℝ → ℝ) := ∫ y in (0:ℝ)..1, (b y)^2/w

variable {w α x y : ℝ} {z b : ℝ → ℝ}

theorem mass_nn (hw : 0 < w) (z : ℝ → ℝ) : 0 ≤ mass w z :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun _ ↦ mul_nonneg hw.le (sq_nonneg _))

theorem diss_nn (hw : 0 < w) (b : ℝ → ℝ) : 0 ≤ diss w b :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun _ ↦ div_nonneg (sq_nonneg _) hw.le)

theorem window_mono {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ s, 0 ≤ f s)
    (hx : 0 ≤ x) (hy : y ≤ 1) :
    (∫ u in x..y, f u) ≤ ∫ u in (0:ℝ)..1, f u := by
  have hi := hc.intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 y) (hi y 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)]
  exact (le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall hx hn)).trans
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hy hn))

theorem two_squares (hw : 0 < w) (ha : 0 < α) (u v : ℝ) :
    |2*u*v| ≤ α*(w*u^2)+(v^2/w)/α := by
  rw [abs_le]
  constructor
  · field_simp
    <;> nlinarith only [sq_nonneg (α*w*u+v)]
  · field_simp
    <;> nlinarith only [sq_nonneg (α*w*u-v)]

theorem square_window (hw : 0 < w) (ha : 0 < α) (hz : Continuous z)
    (hb : Continuous b) (hd : ∀ s, HasDerivAt z (b s) s)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    |(z y)^2-(z x)^2| ≤ α*mass w z+diss w b/α := by
  have h₁ : Continuous (fun s ↦ w*(z s)^2) := continuous_const.mul (hz.pow 2)
  have h₂ : Continuous (fun s ↦ (b s)^2/w) := (hb.pow 2).div_const w
  have hh : Continuous (fun s ↦ 2*z s*b s) := (continuous_const.mul hz).mul hb
  have hv (s : ℝ) : HasDerivAt (fun a ↦ (z a)^2) (2*z s*b s) s := by
    simpa using! (hd s).pow 2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hv s)
    (hh.intervalIntegrable (μ := volume) x y)
  rw [← he,← Real.norm_eq_abs]
  apply le_trans (b := ∫ s in x..y, |2*z s*b s|)
  · rw [intervalIntegral.integral_of_le hxy,intervalIntegral.integral_of_le hxy]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict (Ioc x y)) (fun s ↦ 2*z s*b s)
  let G := fun s ↦ α*(w*(z s)^2)+((b s)^2/w)/α
  have hc : Continuous G := (continuous_const.mul h₁).add (h₂.div_const _)
  have hn (s : ℝ) : 0 ≤ G s := by unfold G; positivity
  apply (intervalIntegral.integral_mono_on hxy (hh.abs.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun s _ ↦ two_squares hw ha _ _)).trans
  apply (window_mono hc hn hx hy).trans_eq
  have hi := (h₁.intervalIntegrable (μ := volume) 0 1).const_mul α
  have hj := (h₂.intervalIntegrable (μ := volume) 0 1).mul_const α⁻¹
  unfold G mass diss
  simp_rw [div_eq_mul_inv _ α]
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

theorem anchor_bound (hw : 0 < w) (ha : 0 < α) (hz : Continuous z)
    (hb : Continuous b) (hd : ∀ s, HasDerivAt z (b s) s)
    (he : ∃ u ∈ Icc (0:ℝ) 1, (z u)^2 ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (z y)^2 ≤ 1+α*mass w z+diss w b/α := by
  obtain ⟨u,hu,hh⟩ := he
  rcases le_total u y with h|h
  · have hi := (abs_le.mp (square_window hw ha hz hb hd hu.1 hy.2 h)).2
    linarith only [hi,hh]
  · have hi := (abs_le.mp (square_window hw ha hz hb hd hy.1 hu.2 h)).1
    linarith only [hi,hh]

theorem fourth_moment (hw : 0 < w) (hz : Continuous z)
    (hb : Continuous b) (hd : ∀ s, HasDerivAt z (b s) s)
    (he : ∃ u ∈ Icc (0:ℝ) 1, (z u)^2 ≤ 1) :
    mass w (fun s ↦ (z s)^2) ≤ mass w z * (1+mass w z+diss w b) := by
  let S := 1+mass w z+diss w b
  have hi : Continuous (fun s ↦ w*((z s)^2)^2) := continuous_const.mul ((hz.pow 2).pow 2)
  have hj : Continuous (fun s ↦ w*(z s)^2) := continuous_const.mul (hz.pow 2)
  change (∫ s in (0:ℝ)..1, w*((z s)^2)^2) ≤ (∫ s in (0:ℝ)..1, w*(z s)^2)*S
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on zero_le_one (hi.intervalIntegrable _ _)
    ((hj.intervalIntegrable _ _).mul_const S)
  intro s hs
  have hu : (z s)^2 ≤ S := by
    simpa only [S,one_mul,div_one] using anchor_bound hw zero_lt_one hz hb hd he hs
  exact (show w*((z s)^2)^2=w*(z s)^2*(z s)^2 by ring).trans_le
    (mul_le_mul_of_nonneg_left hu (by positivity))

#print axioms mass_nn
#print axioms diss_nn
#print axioms window_mono
#print axioms two_squares
#print axioms square_window
#print axioms anchor_bound
#print axioms fourth_moment

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
