import Helmholtz.P1S6HankelSector

/-! Lemma 6.3, lines 2513–2555. Class C. Cauchy estimates on a fixed radius in the unscaled distance variable. In particular, constants are independent of h down to zero. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter Complex Metric
namespace Helmholtz.Instability.P1Flow.Hankel

variable {B : ℂ → ℂ} {t s : ℝ}

theorem complex_jets {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ];exact ih.deriv

theorem real_restriction {f : ℂ → ℂ} (hf : ∀ s : ℝ, 0 < s → AnalyticAt ℂ f s)
    (hs : 0 < s) (n : ℕ) :
    iteratedDeriv n (fun r : ℝ => f r) s = iteratedDeriv n f (s:ℂ) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have he : iteratedDeriv n (fun r : ℝ => f r) =ᶠ[𝓝 s]
        (fun r : ℝ => iteratedDeriv n f (r:ℂ)) :=
      (lt_mem_nhds hs).mono (fun _ hr => ih hr)
    rw [he.deriv_eq]
    exact (complex_jets (hf s hs) n).differentiableAt.hasDerivAt.comp_ofReal.deriv

theorem Outgoing.smooth (h : Outgoing B) (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun r : ℝ => scaled B t r) (Ioi (1/32:ℝ)) := by
  intro r hr
  have hp : 0 < (r:ℂ).re := by rw [ofReal_re];linarith [show 1/32 < r from hr]
  have ha : ContDiffAt ℂ ∞ (scaled B t) (r:ℂ) := (h.scaled_analytic ht hp).contDiffAt
  exact ((ha.restrict_scalars ℝ).comp r Complex.ofRealCLM.contDiff.contDiffAt).contDiffWithinAt

theorem Outgoing.cauchy (h : Outgoing B) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t s : ℝ), 0 < t → t ≤ 1 → 1/32 < s →
      ‖iteratedFDeriv ℝ n (fun r : ℝ => scaled B t r) s‖ ≤ C := by
  obtain ⟨D,hD,hb⟩ := h.bounded
  refine ⟨n.factorial * D / (1/64)^n,by positivity,fun t s ht ht' hs => ?_⟩
  have hd : DiffContOnCl ℂ (scaled B t) (ball (s:ℂ) (1/64)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hp := disk_inside hs (closure_ball_subset_closedBall hz)
    exact (h.scaled_analytic ht (by linarith : 0 < z.re)).differentiableAt.differentiableWithinAt
  have he (r : ℝ) (hr : 0 < r) : AnalyticAt ℂ (scaled B t) (r:ℂ) :=
    h.scaled_analytic ht (by simpa using hr)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,real_restriction he (by linarith)]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hd
    (fun z hz => hb _ (disk_scaled hs (sphere_subset_closedBall hz) ht ht'))

#print axioms complex_jets
#print axioms real_restriction
#print axioms Outgoing.smooth
#print axioms Outgoing.cauchy
end Helmholtz.Instability.P1Flow.Hankel

