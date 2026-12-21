import Helmholtz.P1S5PhysicalClass

/-!
Theorem 1.2, lines 2045 and 2106–2114. A single amplitude cutoff
works for the two signs and all scales of a family with the usual
scale-invariant derivative bounds. Membership and the identity for
the physical energy norm need no forward solution.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Data Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff

variable {l : ℕ} {β ε h A m a : ℝ} {f : Plane → ℝ}

theorem scaled.amplitude (hf : scaled f (l+1) A h 0) (hh : 0 < h)
    (a m : ℝ) :
    scaled (fun x => 1+a*h^m*f x-1) (l+1) (|a| * A) h m := by
  have hg := (hf.times (a*h^m)).changeOrder hh m
  have hc : |a*h^m| * A * h^(0-m) = |a| * A := by
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hh m),zero_sub,Real.rpow_neg hh.le]
    have hn := (Real.rpow_pos_of_pos hh m).ne'
    field_simp
  rw [hc] at hg
  simpa only [add_sub_cancel_left] using hg

def allowedAmplitude (l : ℕ) (ε A : ℝ) := min (1/2) (ε/((l:ℝ)+3)) / A

theorem allowedAmplitude_pos (l : ℕ) (he : 0 < ε) (hA : 0 < A) :
    0 < allowedAmplitude l ε A := by
  unfold allowedAmplitude
  positivity

theorem scaled.physical (hf : scaled f (l+1) A h 0)
    (hs : tsupport f ⊆ closedBall 0 (1/2)) (hh : 0 < h) (hh' : h ≤ 1) (hA : 0 < A)
    (ha : |a| ≤ allowedAmplitude l ε A) (hb : 0 < β) (hv : β ≤ 1) (hl : 2 ≤ l) :
    ∃ u ∈ smallClass l β ε,
      u.n = (fun z => 1+a*h^((l:ℝ)+β)*f z) ∧
      twoSize u ≤ 3*(|a| * A)*h^((l:ℝ)+β-2) := by
  have h := le_min_iff.mp ((le_div_iff₀ hA).mp ha)
  have h' : ((l:ℝ)+3)*(|a| * A) ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h.2
  apply (hf.amplitude hh a ((l:ℝ)+β)).medium _ (by positivity) h.1 h' hh hh' hb hv hl
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  apply hs
  apply subset_tsupport f
  intro hzero
  exact hz (by simp [hzero])

theorem scaled.signed_pair (hf : scaled f (l+1) A h 0)
    (hs : tsupport f ⊆ closedBall 0 (1/2)) (hh : 0 < h) (hh' : h ≤ 1) (hA : 0 < A)
    (ha : 0 < a) (ha' : a ≤ allowedAmplitude l ε A)
    (hb : 0 < β) (hv : β ≤ 1) (hl : 2 ≤ l) :
    let m := (l:ℝ)+β
    ∃ u ∈ smallClass l β ε, ∃ v ∈ smallClass l β ε,
      u.n = (fun z => 1+a*h^m*f z) ∧ v.n = (fun z => 1+(-a)*h^m*f z) ∧
      max (twoSize u) (twoSize v) ≤ 3*(a*A)*h^(m-2) ∧
      energyError u v ^ 2 = (2*a*h^m)^2 * ∫ z, (f z)^2 := by
  let m := (l:ℝ)+β
  have hplus : |a| ≤ allowedAmplitude l ε A := (abs_of_pos ha).le.trans ha'
  have hminus : |-a| ≤ allowedAmplitude l ε A := (abs_neg a).le.trans hplus
  obtain ⟨u,hu,hu',h1⟩ := hf.physical hs hh hh' hA hplus hb hv hl
  obtain ⟨v,hv',hv'',h2⟩ := hf.physical hs hh hh' hA hminus hb hv hl
  rw [abs_of_pos ha] at h1
  rw [abs_neg,abs_of_pos ha] at h2
  refine ⟨u,hu,v,hv',hu',hv'',max_le h1 h2,?_⟩
  rw [energyError,← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u.l2 v.l2,u.l2_ae,v.l2_ae] with z hz hzu hzv
  rw [Real.inner_apply,hz,Pi.sub_apply,hzu,hzv,hu',hv'']
  ring

#print axioms scaled.amplitude
#print axioms allowedAmplitude_pos
#print axioms scaled.physical
#print axioms scaled.signed_pair
end Helmholtz.P1S5Flow
end
