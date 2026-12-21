import Helmholtz.P1RayGraph
import Helmholtz.P1RayMollify

/-!
Class C, Lemma 5.5, source/main.tex lines 1681–1684.
Density of smooth functions supported strictly inside the disk for H¹
functions supported in the closed disk. The L² test representative and
the H¹ graph coordinate are approximated by a common sequence.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data Helmholtz.P1RayFourier MeasureTheory Filter Metric
open scoped Topology
set_option maxHeartbeats 900000

theorem supported_representative {v : Contrast} (hv : Supported v) :
    ∃ f : Plane → ℝ, (v : Plane → ℝ) =ᵐ[volume] f ∧ Integrable f volume ∧
      Function.support f ⊆ ball (0:Plane) 1 := by
  let B := ball (0:Plane) 1
  let f := B.indicator (⇑v)
  have he : (v : Plane → ℝ) =ᵐ[volume] f := by
    filter_upwards [hv] with z hz
    by_cases h : z ∈ B
    · exact (Set.indicator_of_mem h _).symm
    · rw [show f z = 0 from Set.indicator_of_notMem h _]
      exact hz (by simpa [B] using h)
  have hi := ((Lp.memLp v).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0:Plane) 1)
  refine ⟨f,he,(hi.mono_set ball_subset_closedBall).integrable_indicator measurableSet_ball,?_⟩
  intro z hz
  by_contra hn
  exact hz (Set.indicator_of_notMem hn _)

theorem disc_density : DiscDensity := by
  intro v g hv hg
  obtain ⟨f,hvf,hf,hs⟩ := supported_representative hv
  have he := hat_ae hv hvf
  let t := fun n : ℕ => (1 / ((n:ℝ)+1))/4
  let a := fun n : ℕ => 1 - 3*t n
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ha (n : ℕ) : 0 < a n := by
    have hu : (1:ℝ) / ((n:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    unfold a t
    linarith
  have hb (n : ℕ) : a n + 2*t n < 1 := by unfold a; linarith [ht n]
  have ht₀ : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 4
  have ha₀ : Tendsto a atTop (𝓝 1) := by
    simpa [a] using (tendsto_const_nhds (x := (1:ℝ))).sub (ht₀.const_mul 3)
  choose i hi using fun n => smooth_test (ha n) (ht n) (hb n) hf hs
  have hi' (n : ℕ) : ∀ᵐ ξ ∂(volume : Measure Plane),
      ‖freq (i n).val ξ‖ ≤ (a n)^2 * ‖freq v (a n • ξ)‖ := by
    have he' := (Measure.quasiMeasurePreserving_smul (volume : Measure Plane) (ha n).ne').ae he
    filter_upwards [hi n,he'] with ξ hξ hξ'
    rw [hξ,hξ',norm_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (bump_hat_bound _)
  choose w hw hw' using fun n => graph_contract (ha n)
    (show a n ≤ 1 by linarith [ht n,hb n]) hg (i := i n) (hi' n)
  have hlim : Tendsto w atTop (𝓝 g) := by
    refine strong_of_lim_energy g w ?_ (fun _ => ‖g‖^2) tendsto_const_nhds hw'
    filter_upwards [ae_all_iff.mpr hi,ae_all_iff.mpr hw,he,hg] with ξ hξ hξ' hfreq hgr
    simp only [hξ',hξ,hgr,hfreq]
    have h₁ := (hat_cont hf).continuousAt.tendsto.comp (ha₀.smul_const ξ)
    have h₂ := (hat_cont bump_int).continuousAt.tendsto.comp (ht₀.smul_const ξ)
    have hl := (((ha₀.pow 2).smul h₁).mul h₂).const_smul (weight ξ)
    simpa [Function.comp_def,bump_hat_zero] using hl
  have hval : Tendsto (fun n => (i n).val) atTop (𝓝 v) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => graph_dist (hw n) hg)
      (tendsto_iff_dist_tendsto_zero.mp hlim)
  exact mem_closure_iff_seq_limit.mpr ⟨fun n => ((i n).val,w n),
    (fun n => ⟨i n,rfl,hw n⟩), hval.prodMk_nhds hlim⟩

#print axioms supported_representative
#print axioms disc_density
end Helmholtz.Interfaces.RayCompactness
end
