import CnPairError

/-!
Appendix A. A single comparison inequality is used on every subinterval with equal left endpoint. Curves arise from closed-interval Hamilton identities.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

open Coarse

def distance (X P Y Q : ℝ → Plane) (t : ℝ) := ‖Y t-X t‖+‖Q t-P t‖
def slopeCost (f : Fn) (C : ℝ) (X Y : ℝ → Plane) (t : ℝ) :=
  speedCost C + 2*cost (size f) X Y t
def speedOf (m : Fn) (X P : ℝ → Plane) (t : ℝ) := Coarse.velocity m (X t) (P t)

variable {a b t T A r C : ℝ} {m f : Fn} {X P Y Q : ℝ → Plane}

theorem distance_nonneg (X P Y Q : ℝ → Plane) (t : ℝ) :
    0 ≤ distance X P Y Q t := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem dist_zero (h : distance X P Y Q t ≤ 0) : X t = Y t ∧ P t = Q t := by
  unfold distance at h
  have h₁ : ‖Y t-X t‖ = 0 := by linarith [norm_nonneg (Q t-P t),norm_nonneg (Y t-X t)]
  have h₂ : ‖Q t-P t‖ = 0 := by linarith [norm_nonneg (Q t-P t)]
  exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp h₁)).symm,(sub_eq_zero.mp (norm_eq_zero.mp h₂)).symm⟩

theorem norm_change (ht : a ≤ t) {D : ℝ → Plane} (h₀ : X a = Y a) (hc : Continuous D)
    (hd : ∀ s ∈ Icc a t, HasDerivAt (fun v ↦ Y v-X v) (D s) s) :
    ‖Y t-X t‖ ≤ ∫ s in a..t, ‖D s‖ := by
  have hh (s : ℝ) (hs : s ∈ uIcc a t) := hd s (by simpa only [uIcc_of_le ht] using hs)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hh
    (hc.intervalIntegrable (μ := volume) a t)
  rw [h₀,sub_self,sub_zero] at hi
  rw [← hi,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  exact norm_integral_le_integral_norm _

theorem speed_cont (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hx : Curve m T X P) :
    Continuous (speedOf m X P) := velocity_cont hm hd.continuous hx.xcont hx.pcont

theorem slope_cont (h : test f) (C : ℝ) (hx : Continuous X) (hy : Continuous Y) :
    Continuous (slopeCost f C X Y) := by
  obtain ⟨_,_,hb⟩ := size_bounded h
  exact continuous_const.add (continuous_const.mul (cost_cont (size_cont h) hx hy hb))

theorem slope_nn (hC : 0 < C) (f : Fn) (X Y : ℝ → Plane) (t : ℝ) :
    0 ≤ slopeCost f C X Y t := by
  have he := cost_nn X Y (size_nn f) t
  unfold slopeCost speedCost
  positivity

theorem error_point (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : Mollified m A r f)
    (hx : Curve m T X P) (Y Q : ℝ → Plane) (ht : t ∈ Icc 0 T) :
    ‖speedOf m Y Q t-speedOf m X P t‖ + ‖force m (Y t)-force m (X t)‖ ≤
      slopeCost f C X Y t * distance X P Y Q t + 2*(A*rate r) := by
  have hp : ‖P t‖ ≤ C+1 := by nlinarith [(hx.mass _ ht).trans_le (hm.upper _),hm.one]
  apply (add_le_add (velocity_change hm hd (X t) (Y t) (P t) (Q t) hp)
    (force_change h X Y t)).trans
  unfold slopeCost distance
  nlinarith only [mul_nonneg (cost_nn X Y (size_nn f) t) (norm_nonneg (Q t-P t))]

theorem error_integral (hm : Bounds m C) (hd : ContDiff ℝ 1 m)
    (h : Mollified m A r f) (hA : 0 < A) (hx : Curve m T X P) (hy : Curve m T Y Q)
    (ha : 0 ≤ a) (hb : b ≤ T) (ht : t ∈ Icc a b)
    (h₀ : X a = Y a) (h₁ : P a = Q a) :
    distance X P Y Q t ≤ (b-a)*2*A*rate r +
      ∫ s in a..t, slopeCost f C X Y s * distance X P Y Q s := by
  have hs : Icc a t ⊆ Icc 0 T := Icc_subset_Icc ha (ht.2.trans hb)
  have hv := (speed_cont hm hd hy).sub (speed_cont hm hd hx)
  have hf := force_cont hm hd
  have hu := (hf.comp hy.xcont).sub (hf.comp hx.xcont)
  have hc : Continuous (distance X P Y Q) :=
    (hy.xcont.sub hx.xcont).norm.add (hy.pcont.sub hx.pcont).norm
  have hg := (slope_cont h.regular C hx.xcont hy.xcont).mul hc
  have hₓ := norm_change ht.1 h₀ hv (fun s hₛ ↦ (hy.dx _ (hs hₛ)).sub (hx.dx _ (hs hₛ)))
  have hₚ := norm_change ht.1 h₁ hu (fun s hₛ ↦ (hy.dp _ (hs hₛ)).sub (hx.dp _ (hs hₛ)))
  apply (add_le_add hₓ hₚ).trans
  have hi := hv.norm.intervalIntegrable (μ := volume) a t
  have hj := hu.norm.intervalIntegrable (μ := volume) a t
  have hk := hg.intervalIntegrable (μ := volume) a t
  rw [← intervalIntegral.integral_add hi hj]
  apply (intervalIntegral.integral_mono_on ht.1 (hi.add hj) (hk.add intervalIntegrable_const)
    (fun s hₛ ↦ error_point hm hd h hx Y Q (hs hₛ))).trans
  rw [intervalIntegral.integral_add hk intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,add_comm]
  apply add_le_add _ le_rfl
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (mul_pos hA (rate_pos r)).le]

theorem compare_curves (hm : Bounds m C) (hd : ContDiff ℝ 1 m)
    (h : Mollified m A r f) (hA : 0 < A) (hx : Curve m T X P) (hy : Curve m T Y Q)
    (ha : 0 ≤ a) (hb : b ≤ T) (ht : a ≤ b) (h₀ : X a = Y a) (h₁ : P a = Q a) :
    distance X P Y Q b ≤
      (b-a)*2*A*rate r * Real.exp (∫ s in a..b, slopeCost f C X Y s) :=
  gronwall ht (slope_cont h.regular C hx.xcont hy.xcont)
    ((hy.xcont.sub hx.xcont).norm.add (hy.pcont.sub hx.pcont).norm)
    (fun s _ ↦ slope_nn hm.cp f X Y s)
    (fun s hs ↦ error_integral hm hd h hA hx hy ha hb hs h₀ h₁)

#print axioms distance_nonneg
#print axioms dist_zero
#print axioms norm_change
#print axioms speed_cont
#print axioms slope_cont
#print axioms slope_nn
#print axioms error_point
#print axioms error_integral
#print axioms compare_curves

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
