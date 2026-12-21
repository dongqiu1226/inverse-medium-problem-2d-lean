import Helmholtz.P1S5RieszState
import Helmholtz.P1S5RieszUpper
import Helmholtz.P1S5HalfUpper

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Strong convergence on the actual domain of supported samples.
Each Fourier coordinate comes from the same physical approximant.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Symbol
open Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.P1Positive
open MeasureTheory Filter Metric Real
open scoped Topology
set_option maxHeartbeats 1000000

variable {n : Medium} {z : State}

theorem homogeneous_estimate (hn : ContDiff ℝ 4 n.n) :
    ∃ C : ℝ, 0 < C ∧ ∀ v w : Contrast, ∀ u : State,
    Supported v → Scaled n v w → Spectral w u → ‖u‖ ≤ C * ‖half v‖ := by
  obtain ⟨B,hb,h⟩ := half_upper hn
  obtain ⟨L,hl,hh⟩ := riesz_upper
  refine ⟨√L * B,by positivity,?_⟩
  intro v w u hv hw hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [hu.energy_eq,mul_assoc,mul_pow,sq_sqrt hl.le]
  exact (hh _ (hw.support hv)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h v w hv hw) 2) hl.le)

theorem homogeneous_cauchy (hn : ContDiff ℝ 4 n.n)
    {v w : ℕ → Contrast} {u : ℕ → State}
    (hv : ∀ i, Supported (v i)) (hw : ∀ i, Scaled n (v i) (w i))
    (hu : ∀ i, Spectral (w i) (u i)) (hh : CauchySeq (fun i => half (v i))) :
    CauchySeq u := by
  obtain ⟨C,hC,h⟩ := homogeneous_estimate hn
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hh (ε/C) (by positivity)
  refine ⟨N,?_⟩
  intro i hi j hj
  have hm := h _ _ _ (supported_sub (hv i) (hv j)) ((hw i).sub (hw j)) ((hu i).sub (hu j))
  rw [dist_eq_norm]
  refine hm.trans_lt ?_
  rw [half_sub,mul_comm,← dist_eq_norm]
  exact (lt_div_iff₀ hC).mp (hN i hi j hj)

theorem riesz_lift (hn : ContDiff ℝ 4 n.n) (hz : z ∈ Limits) :
    ∃ (v w : ℕ → Contrast) (u : ℕ → State) (U : State),
      (∀ i, Supported (v i)) ∧ (∀ i, Scaled n (v i) (w i)) ∧
      (∀ i, Spectral (w i) (u i)) ∧ Tendsto (fun i => down (v i)) atTop (𝓝 z) ∧
      Tendsto u atTop (𝓝 U) := by
  obtain ⟨v,y,hv,hd,hy⟩ := half_lift hz
  choose w hw _ hi using fun i => weight_exists n (v i) (hv i)
  choose u hu using fun i => spectral_exists (hi i)
  obtain ⟨U,ht⟩ := cauchySeq_tendsto_of_complete (homogeneous_cauchy hn hv hw hu hy.cauchySeq)
  exact ⟨v,w,u,U,hv,hw,hu,hd,ht⟩

#print axioms homogeneous_estimate
#print axioms homogeneous_cauchy
#print axioms riesz_lift
end Helmholtz.P1S5Gain
end
