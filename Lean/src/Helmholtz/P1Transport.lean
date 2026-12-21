import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 6, lines 2519–2559, C. Explicit escape, incidence and
finite-time primitive for the transport recursion. -/
noncomputable section
open MeasureTheory Set
namespace Helmholtz.Instability.P1Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radial (z p : ℝ → E) (t : ℝ) : ℝ := inner ℝ (z t) (p t)

variable {z p g : ℝ → E}

theorem radial_derivative (dz : ∀ t, HasDerivAt z ((2:ℝ) • p t) t)
    (dp : ∀ t, HasDerivAt p (g t) t) (t : ℝ) :
    HasDerivAt (radial z p) (inner ℝ (z t) (g t) + 2 * ‖p t‖^2) t := by
  simpa only [radial, real_inner_smul_left, real_inner_self_eq_norm_sq] using!
    (dz t).inner ℝ (dp t)

theorem radial_growth (dz : ∀ t, HasDerivAt z ((2:ℝ) • p t) t)
    (dp : ∀ t, HasDerivAt p (g t) t)
    (escape : ∀ t, 1/2 ≤ inner ℝ (z t) (g t) + 2 * ‖p t‖^2)
    {s t : ℝ} (hst : s ≤ t) :
    radial z p s + (t-s)/2 ≤ radial z p t := by
  rcases hst.eq_or_lt with he|hlt
  · rw [he]
    linarith
  have hd := radial_derivative dz dp
  obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope (radial z p)
    (fun r => inner ℝ (z r) (g r) + 2 * ‖p r‖^2) hlt
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  have he := (le_div_iff₀ (sub_pos.mpr hlt)).mp ((escape c).trans_eq hc)
  linarith

/-- Uniform return bound on the disk, independent of all symbol seminorms.
The upper frequency endpoint and the perturbation scale do not occur. -/
theorem meeting_time (dz : ∀ t, HasDerivAt z ((2:ℝ) • p t) t)
    (dp : ∀ t, HasDerivAt p (g t) t)
    (escape : ∀ t, 1/2 ≤ inner ℝ (z t) (g t) + 2 * ‖p t‖^2)
    (speed : ∀ t, ‖p t‖ ≤ 2) (start : ‖z 0‖ ≤ 4)
    {t : ℝ} (ht : 0 ≤ t) (hit : ‖z t‖ ≤ 1/2) : t ≤ 18 := by
  have lo := (abs_real_inner_le_norm (z 0) (p 0)).trans
    (mul_le_mul start (speed 0) (norm_nonneg _) (by norm_num))
  have hi := (abs_real_inner_le_norm (z t) (p t)).trans
    (mul_le_mul hit (speed t) (norm_nonneg _) (by norm_num))
  have h := radial_growth dz dp escape ht
  unfold radial at h
  linarith [(abs_le.mp lo).1, (abs_le.mp hi).2]

/-- Incoming sign with an explicit margin, for every ray returning
from the annulus to the support disk. -/
theorem incoming (dz : ∀ t, HasDerivAt z ((2:ℝ) • p t) t)
    (dp : ∀ t, HasDerivAt p (g t) t)
    (escape : ∀ t, 1/2 ≤ inner ℝ (z t) (g t) + 2 * ‖p t‖^2)
    (speed : ∀ t, ‖p t‖ ≤ 2) (start : ‖z 0‖ ≤ 4) (annulus : 2 ≤ ‖z 0‖)
    {t : ℝ} (ht : 0 ≤ t) (hit : ‖z t‖ ≤ 1/2) :
    inner ℝ (z 0) (p 0) < -(1/20) := by
  have hT := meeting_time dz dp escape speed start ht hit
  have hpos : 0 < t := by
    rcases ht.eq_or_lt with he|he
    · rw [← he] at hit; linarith
    exact he
  have hder (r : ℝ) : HasDerivAt (fun s => ‖z s‖^2) (4 * radial z p r) r := by
    convert (dz r).norm_sq using 1
    unfold radial
    rw [real_inner_smul_right]
    ring
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope (fun s => ‖z s‖^2)
    (fun r => 4 * radial z p r) hpos
    (fun r _ => (hder r).continuousAt.continuousWithinAt) (fun r _ => hder r)
  rw [sub_zero, eq_div_iff hpos.ne'] at h
  have hm := radial_growth dz dp escape hc.1.le
  change radial z p 0 < _
  by_contra! hbad
  have hc' : -(1/20) ≤ radial z p c := by linarith [hc.1]
  nlinarith [mul_le_mul_of_nonneg_right hc' ht, norm_nonneg (z t)]

variable {P : Type*}

def primitive (Φ : ℝ → P → P) (T : ℝ) (s : P → ℂ) (x : P) :=
  -(∫ t in (0:ℝ)..T, s (Φ t x))

/-- The flow derivative of the finite-time primitive, including the endpoint
term. Thus one can check the support condition directly before iterating. -/
theorem flow_deriv (Φ : ℝ → P → P) (T : ℝ) (s : P → ℂ) (x : P)
    (ident : Φ 0 x = x) (group : ∀ t u, Φ t (Φ u x) = Φ (u+t) x)
    (hc : Continuous (fun t => s (Φ t x))) :
    HasDerivAt (fun u => primitive Φ T s (Φ u x)) (s x - s (Φ T x)) 0 := by
  let f := fun t => s (Φ t x)
  have hd (a : ℝ) : HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f a) a :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 a)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h := (hd 0).sub ((hd (0 + T)).scomp 0 ((hasDerivAt_id' (0:ℝ)).add_const T))
  have he (u : ℝ) : primitive Φ T s (Φ u x) =
      (∫ t in (0:ℝ)..u, f t) - (∫ t in (0:ℝ)..u+T, f t) := by
    unfold primitive
    simp_rw [group]
    change -(∫ t in (0:ℝ)..T, f (u+t)) = _
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 u) (hc.intervalIntegrable u (u+T))
    change (∫ t in (0:ℝ)..u, f t) + (∫ t in u..u+T, f t) =
      (∫ t in (0:ℝ)..u+T, f t) at hsum
    rw [← hsum]
    abel
  simp_rw [he]
  simpa only [Function.comp_def, f, zero_add, ident, one_smul] using! h

#print axioms radial_derivative
#print axioms radial_growth
#print axioms meeting_time
#print axioms incoming
#print axioms flow_deriv
end Helmholtz.Instability.P1Transport

