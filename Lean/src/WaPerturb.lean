import WaInverse

/-! Lemma 2.2, line 445. Elementary absorption using a single inverse at the
limit. Neither inverse continuity nor a uniform resolvent bound on the
compact frequency window is postulated. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)

theorem perturb_bound {R G T T₀ J : Resolvent} (hi : J*(1-T₀) = 1)
    (hr : R = G+T*R) (hs : ‖J*(T-T₀)‖ ≤ 1/2) :
    ‖R‖ ≤ 2*‖J*G‖ := by
  have h : ‖R‖ ≤ ‖J*G‖ + ‖J*(T-T₀)‖*‖R‖ :=
    (congrArg norm (perturb_equation hi hr)).le.trans
      ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _)))
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg R)]

theorem perturb_limit {R G T : ℕ → Resolvent} {T₀ G₀ J : Resolvent}
    (hi : J*(1-T₀) = 1) (hr : ∀ i, R i = G i+T i*R i)
    (ht : Tendsto T atTop (𝓝 T₀)) (hg : Tendsto G atTop (𝓝 G₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ‖R i‖ ≤ C := by
  have hJ : Tendsto (fun _ : ℕ ↦ J) atTop (𝓝 J) := tendsto_const_nhds
  have h₁ : Tendsto (fun i ↦ ‖J*(T i-T₀)‖) atTop (𝓝 0) := by
    simpa using (hJ.mul (ht.sub (tendsto_const_nhds (x:=T₀)))).norm
  have h₂ : Tendsto (fun i ↦ ‖J*G i‖) atTop (𝓝 ‖J*G₀‖) := (hJ.mul hg).norm
  refine ⟨2*(‖J*G₀‖+1),by positivity,?_⟩
  filter_upwards [h₁.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    h₂.eventually (gt_mem_nhds (show ‖J*G₀‖ < ‖J*G₀‖+1 by linarith))] with i he hf
  have hs : ‖J*(T i-T₀)‖ ≤ 1/2 := le_of_lt he
  exact (perturb_bound hi (hr i) hs).trans (mul_le_mul_of_nonneg_left (le_of_lt hf)
    (by norm_num))

theorem strength_limit {A : ℕ → Resolvent} {A₀ : Resolvent} {k : ℕ → ℝ} {k₀ : ℝ}
    (ha : Tendsto A atTop (𝓝 A₀)) (hk : Tendsto k atTop (𝓝 k₀)) :
    Tendsto (fun i ↦ strength (k i) (A i)) atTop (𝓝 (strength k₀ A₀)) := by
  have h : Tendsto (fun i ↦ (k i:ℂ)) atTop (𝓝 (k₀:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hk
  exact (h.pow 2).smul ha

#print axioms perturb_bound
#print axioms perturb_limit
#print axioms strength_limit
end Helmholtz.WaveWindow.Control
end
