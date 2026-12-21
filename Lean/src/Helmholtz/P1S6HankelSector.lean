import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Liouville

/-! Lemma 6.3, lines 2513–2555. Class C. The named external input is analyticity in the open right half-plane and a zeroth-order large-argument bound for the phase-removed scalar profile. For B=(i/4) H₀⁽¹⁾ these follow from DLMF 10.2(ii), 10.17.5 with δ=π/4. We do not take differentiated asymptotics as input. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter Complex Metric
namespace Helmholtz.Instability.P1Flow.Hankel

def reduced (B : ℂ → ℂ) (z : ℂ) := B z * Complex.exp (-(z * I))

structure Outgoing (B : ℂ → ℂ) : Prop where
  analytic : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ B z
  tail : ∃ R C : ℝ, ∀ z : ℂ, 0 < z.re → R ≤ ‖z‖ → ‖reduced B z‖ ≤ C

def scaled (B : ℂ → ℂ) (t : ℝ) (z : ℂ) := reduced B (z/(t:ℂ))

variable {B : ℂ → ℂ} {t : ℝ} {z : ℂ}

theorem Outgoing.reduced_analytic (h : Outgoing B) (hz : 0 < z.re) :
    AnalyticAt ℂ (reduced B) z :=
  (h.analytic z hz).mul ((analyticAt_id.mul analyticAt_const).neg.cexp')

theorem Outgoing.bounded (h : Outgoing B) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1/64 ≤ z.re → ‖reduced B z‖ ≤ C := by
  obtain ⟨R,C,hC⟩ := h.tail
  have hs := (isCompact_closedBall (0:ℂ) R).inter_right
    (isClosed_le (continuous_const (y:=(1/64:ℝ))) Complex.continuous_re)
  have ht : ContinuousOn (reduced B) (closedBall (0:ℂ) R ∩ {z : ℂ | 1/64 ≤ z.re}) :=
    fun z hz => (h.reduced_analytic (by linarith [show 1/64 ≤ z.re from hz.2])).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn ht
  refine ⟨max 1 (max C D),zero_lt_one.trans_le (le_max_left _ _),fun z hz => ?_⟩
  apply le_trans _ (le_max_right _ _)
  rcases le_total R ‖z‖ with hr|hr
  · exact (hC z (by linarith) hr).trans (le_max_left _ _)
  exact (hD z ⟨by simpa [Metric.mem_closedBall] using hr,hz⟩).trans (le_max_right _ _)

theorem Outgoing.scaled_analytic (h : Outgoing B) (ht : 0 < t) (hz : 0 < z.re) :
    AnalyticAt ℂ (scaled B t) z := by
  have he : 0 < (z/(t:ℂ)).re := by rw [Complex.div_ofReal_re];exact div_pos hz ht
  exact (h.reduced_analytic he).comp (f:=fun w : ℂ => w/(t:ℂ)) (analyticAt_id.div_const (c:=(t:ℂ)))

theorem disk_inside {s : ℝ} (hs : 1/32 < s) (hz : z ∈ closedBall (s:ℂ) (1/64)) :
    1/64 ≤ z.re := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have he := (neg_le_abs (z-(s:ℂ)).re).trans
    ((Complex.abs_re_le_norm _).trans hz)
  rw [Complex.sub_re,Complex.ofReal_re] at he
  linarith

theorem disk_scaled {s : ℝ} (hs : 1/32 < s) (hz : z ∈ closedBall (s:ℂ) (1/64))
    (ht : 0 < t) (ht' : t ≤ 1) : 1/64 ≤ (z/(t:ℂ)).re := by
  rw [Complex.div_ofReal_re,le_div_iff₀ ht]
  exact (mul_le_of_le_one_right (by norm_num) ht').trans (disk_inside hs hz)

#print axioms Outgoing.reduced_analytic
#print axioms Outgoing.bounded
#print axioms Outgoing.scaled_analytic
#print axioms disk_inside
#print axioms disk_scaled
end Helmholtz.Instability.P1Flow.Hankel

