import CnTestRellich

/-!
Lemma 3.1, line 589. Verify compact support and the outgoing condition
for a test on B₇. The source is the unscaled Helmholtz residual. Recover
only the values needed inside the cutoff instead of postulating a global
resolvent identity.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.Concentration (basisVec)
open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent
open Helmholtz.WaveWindow.FirstWave
open Helmholtz.WaveWindow.FirstWave.PlanarTests
  (Sample Test Regular axis dir d₀ d₁ negLap valField opField value operator value_ae op_ae
    gradient green spatialLength length_nonneg poincare source source_mem value_square_upper
    space_mass source_square_upper disk_integrable line_deriv integral_direction_zero)
namespace Helmholtz.WaveWindow.Control


variable {φ : Field} {m : Medium} {k C : ℝ} {R : Resolvent}

theorem sample_support (h : Here 7 φ) (m : Medium) (k : ℝ) :
    tsupport (source m k (sampleOf h)) ⊆ Metric.closedBall (0:Plane) 7 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := vanishing_test h hn.le
  apply hx
  rw [source,sample_lap]
  simp [h₁,h₂,sampleOf]

theorem sample_radiates (h : Here 7 φ) (k : ℝ) : radiates (1/k) φ := by
  have he : ∀ᶠ x in Bornology.cobounded Plane, φ =ᶠ[𝓝 x] fun _ ↦ (0:ℂ) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (7:ℝ))]
      with x hx
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact (vanishing_test h hy.le).1
  refine ⟨Eventually.of_forall (h.1.differentiable (by simp)),?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with x hx
  have hz : φ x = 0 := hx.eq_of_nhds
  simp [radial,hx.fderiv_eq,hz]

theorem sample_square (h : Here 7 φ) (hm : OriginalMedium m) (hk : 0 < k)
    (hr : cutResolvent R m k 7 7) (hc : ‖R‖ ≤ C/k) :
    k^2*(∫ x, ‖φ x‖^2) ≤ C^2*∫ x, ‖source m k (sampleOf h) x‖^2 := by
  let s := source m k (sampleOf h)
  have h₀ : MemLp s 2 volume := source_mem hm.1.continuous k _
  let f : Space := h₀.toLp s
  have hf : ∀ᵐ x : Plane, f x = s x := h₀.coeFn_toLp
  have ha := hr φ s f h.1.continuous (sample_support h _ _) hf
    (sample_forced h m k) (sample_radiates h k)
  have hb : ‖Helmholtz.WaveWindow.FirstWave.PlanarTests.plain (sampleOf h)‖ ≤ ‖R f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ha,Helmholtz.WaveWindow.FirstWave.PlanarTests.plain_ae (sampleOf h)]
      with x hx hy
    rw [hy]
    change ‖φ x‖ ≤ _
    rcases le_total ‖x‖ 7 with ht|ht
    · exact le_of_eq (congrArg norm (hx ht).symm)
    · rw [(vanishing_test h ht).1,norm_zero]
      exact norm_nonneg _
  have hi := (hb.trans (R.le_opNorm f)).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hk] at hi
  have hh := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hk.le) hi 2
  rw [mul_pow,mul_pow,space_mass,space_mass,mul_comm _ (k^2)] at hh
  have hu :
      (∫ x, ‖Helmholtz.WaveWindow.FirstWave.PlanarTests.plain (sampleOf h) x‖^2) =
        ∫ x, ‖φ x‖^2 := by
    apply integral_congr_ae
    filter_upwards [Helmholtz.WaveWindow.FirstWave.PlanarTests.plain_ae (sampleOf h)]
      with x hx
    exact congrArg (fun z : ℂ ↦ ‖z‖^2) hx
  have hv : (∫ x, ‖f x‖^2) = ∫ x, ‖s x‖^2 := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx]
  rw [hu,hv] at hh
  exact hh

#print axioms sample_support
#print axioms sample_radiates
#print axioms sample_square

end Helmholtz.WaveWindow.Control
end
