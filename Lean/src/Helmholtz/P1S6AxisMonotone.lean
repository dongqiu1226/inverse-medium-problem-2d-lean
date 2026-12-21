import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Lemma 6.2, lines 2224–2237, 2374–2382. Class C. The available time bound converts a small horizontal derivative into one-sided motion between any two patch visits. -/
noncomputable section
open Filter Set Topology
namespace Helmholtz.Instability.P1Flow
namespace Axis

variable {p f x y : ℝ → ℝ} {q s a b w c : ℝ}


theorem between (hs : s ≤ 19) (hq : q ∈ Icc 0 s) (hc : 1/2 ≤ |p q|)
    (dx : ∀ r, HasDerivAt x (2*p r) r) (dp : ∀ r, HasDerivAt p (f r) r)
    (hf : ∀ r, |f r| ≤ 1/100) (ha : x 0 ∈ Ioo a b) (hb : x s ∈ Ioo a b) :
    ∀ r ∈ Icc 0 s, x r ∈ Ioo a b := by
  have h₁ (u : ℝ) (hu : u ∈ Icc 0 s) : |p u - p q| ≤ 19/100 := by
    have hh := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (dp t).hasDerivWithinAt)
      (fun t _ => show ‖f t‖ ≤ 1/100 by rw [Real.norm_eq_abs];exact hf t)
      hq hu
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
    have hz : |u-q| ≤ 19 := abs_le.mpr ⟨by linarith [hu.1,hq.2],by linarith [hu.2,hq.1]⟩
    linarith
  have hx : ContinuousOn x (Icc 0 s) := fun r _ => (dx r).continuousAt.continuousWithinAt
  have h₀ := left_mem_Icc.mpr (hq.1.trans hq.2)
  have hₛ := right_mem_Icc.mpr (hq.1.trans hq.2)
  rcases le_total 0 (p q) with hh|hh
  · rw [abs_of_nonneg hh] at hc
    have hd : StrictMonoOn x (Icc 0 s) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hx
      (fun r hr => by rw [(dx r).deriv];linarith [(abs_le.mp (h₁ r (interior_subset hr))).1])
    intro r hr
    exact ⟨ha.1.trans_le (hd.monotoneOn h₀ hr hr.1), (hd.monotoneOn hr hₛ hr.2).trans_lt hb.2⟩
  rw [abs_of_nonpos hh] at hc
  have hd : StrictAntiOn x (Icc 0 s) := strictAntiOn_of_deriv_neg (convex_Icc _ _) hx
    (fun r hr => by rw [(dx r).deriv];linarith [(abs_le.mp (h₁ r (interior_subset hr))).2])
  intro r hr
  exact ⟨hb.1.trans_le (hd.antitoneOn hr hₛ hr.2),(hd.antitoneOn h₀ hr hr.1).trans_lt ha.2⟩

theorem displacement (hs : 0 < s) (dx : ∀ r, HasDerivAt x (2*p r) r)
    (hp : ∀ r ∈ Icc 0 s, p r = p q) : x s - x 0 = 2*p q*s := by
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope x (fun r => 2*p r) hs
    (fun u _ => (dx u).continuousAt.continuousWithinAt) (fun u _ => dx u)
  rw [hp r (Ioo_subset_Icc_self hr),sub_zero] at he
  exact ((eq_div_iff hs.ne').mp he).symm

#print axioms between
#print axioms displacement
end Axis
end Helmholtz.Instability.P1Flow

