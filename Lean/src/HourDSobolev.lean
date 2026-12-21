import HourDOptics

/-! The H^(5/2) branch. C¹ convergence and common physical support imply
pointwise convergence of the Fourier transforms. Fatou's lemma preserves
the weighted L² bound with exactly the original radius. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ENNReal
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace
open Helmholtz.Nontrapping.PhysicalPrior (vacuum)
namespace Helmholtz.HourD

variable {u : Medium} {m : Plane → ℝ} {M : ℝ}

theorem raw_sobolev (hu : Nontrapping.PhysicalPrior.Sobolev (5/2) M u) :
    Sobolev (5/2) (lifted (contrast u.n)) M := by
  have he : lifted (contrast u.n) = Direct.Comparison.contrast u.n vacuum.n := by
    funext x
    simp [lifted,contrast,Direct.Comparison.contrast,vacuum]
  rw [he]
  exact ⟨(prior_transfer _ _ _).mp hu.1,by rw [← prior_integral]; exact hu.2⟩

theorem fatou_nonnegative {f : ℕ → Plane → ℝ} {g : Plane → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ i, Continuous (f i)) (hg : Continuous g)
    (hp : ∀ i x, 0 ≤ f i x) (hq : ∀ x, 0 ≤ g x)
    (hi : ∀ i, Integrable (f i)) (hb : ∀ i, (∫ ξ, f i ξ) ≤ B)
    (ht : ∀ ξ, Tendsto (fun i => f i ξ) atTop (𝓝 (g ξ))) :
    Integrable g ∧ (∫ ξ, g ξ) ≤ B := by
  let F := fun i ξ => ENNReal.ofReal (f i ξ)
  have hm (i : ℕ) : Measurable (F i) := (hc i).measurable.ennreal_ofReal
  have he : (fun ξ => ENNReal.ofReal (g ξ)) =ᵐ[volume]
      fun ξ => liminf (fun i => F i ξ) atTop :=
    ae_of_all _ fun ξ => (ENNReal.tendsto_ofReal (ht ξ)).liminf_eq.symm
  have hh : (∫⁻ ξ, ENNReal.ofReal (g ξ)) ≤ ENNReal.ofReal B := by
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le hm).trans ?_
    refine le_trans (liminf_le_liminf (v := fun _ => ENNReal.ofReal B)
      (Eventually.of_forall ?_)) (by simp)
    intro i
    change (∫⁻ ξ, ENNReal.ofReal (f i ξ)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i))]
    exact ENNReal.ofReal_le_ofReal (hb i)
  have hn : 0 ≤ᵐ[volume] g := Eventually.of_forall hq
  have hj := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hn).mp
    (lt_of_le_of_lt hh ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hj hn] at hh
  exact ⟨hj,(ENNReal.ofReal_le_ofReal_iff hB).mp hh⟩

theorem hat_limit {v : ℕ → Medium} {b : ℝ}
    (hb : ∀ i x, (v i).n x ≤ b) (ht : convergesC1 (fun i => (v i).n) m)
    (ξ : Plane) :
    Tendsto (fun i => hat (lifted (contrast (v i).n)) ξ) atTop
      (𝓝 (hat (lifted (contrast m)) ξ)) := by
  let K := Metric.closedBall (0:Plane) 1
  let w := K.indicator (fun _ => |b|+1)
  have hi : Integrable w := (integrable_indicator_iff
    (show MeasurableSet K from measurableSet_closedBall)).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hp (i : ℕ) (x : Plane) : ‖waveValue (contrast (v i).n) ξ x‖ ≤ w x := by
    rw [wave_norm,Real.norm_eq_abs,contrast]
    by_cases hx : x ∈ K
    · rw [show w x = |b|+1 from indicator_of_mem hx _]
      have ho := (v i).pos x
      exact abs_le.mpr ⟨by linarith [abs_nonneg b],by linarith [hb i x,le_abs_self b]⟩
    have hh : 1 < ‖x‖ := by simpa [K,Metric.mem_closedBall] using hx
    simp [w,hx,(v i).exterior x hh.le]
  have hv (x : Plane) : Tendsto (fun i => waveValue (contrast (v i).n) ξ x) atTop
      (𝓝 (waveValue (contrast m) ξ x)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      ((limit_value ht x).sub_const 1)).const_mul _
  have hc (i : ℕ) : Continuous (waveValue (contrast (v i).n) ξ) :=
    wave_fixed ((v i).cont.sub continuous_const) _
  have hh := tendsto_integral_of_dominated_convergence w
    (fun i => (hc i).aestronglyMeasurable) hi (fun i => ae_of_all _ (hp i))
    (ae_of_all _ hv)
  exact hh.const_mul ((↑(2*π:ℝ):ℂ)⁻¹)

theorem sobolev_limit {v : ℕ → Medium} {b : ℝ} (hm : Continuous m)
    (hb : ∀ i x, (v i).n x ≤ b) (ht : convergesC1 (fun i => (v i).n) m)
    (hp : ∀ i, Nontrapping.PhysicalPrior.Sobolev (5/2) M (v i)) :
    MetricClass m M := by
  have hc (n : Plane → ℝ) (hn : Continuous n) (hf : flatOutside n 1) :
      Continuous (powerEnergy (5/2) (lifted (contrast n))) := by
    have hd : Continuous (contrast n) := hn.sub continuous_const
    have hh := plane_hat_cont hd (hd.integrable_of_hasCompactSupport (compact_contrast hf))
    exact ((show Continuous (fun ξ : Plane => 1+‖ξ‖^2) by fun_prop).rpow_const (p := (5/2:ℝ))
      (fun ξ => Or.inl (by positivity))).mul (hh.norm.pow 2)
  refine Or.inr ⟨hm,?_⟩
  apply fatou_nonnegative (sq_nonneg M) (fun i => hc _ (v i).cont (exterior _))
    (hc _ hm (flat_limit ht)) (fun _ _ => by unfold powerEnergy; positivity)
    (fun _ => by unfold powerEnergy; positivity)
    (fun i => (raw_sobolev (hp i)).1) (fun i => (raw_sobolev (hp i)).2)
  intro ξ
  exact ((hat_limit hb ht ξ).norm.pow 2).const_mul _

theorem sobolev_jets (o : OpticalFacts) (M : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ u : Medium, Nontrapping.PhysicalPrior.Sobolev (5/2) M u →
      ContDiff ℝ 1 u.n ∧ ∀ x y,
        ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ L*‖x-y‖^(1/4:ℝ) := by
  obtain ⟨L,hL,h⟩ := o.embedding M
  refine ⟨L,hL,?_⟩
  intro u hu
  obtain ⟨hd,hh⟩ := h _ (u.cont.sub continuous_const)
    (compact_contrast (exterior u)) (raw_sobolev hu)
  have hg (x : Plane) : fderiv ℝ u.n x = fderiv ℝ (contrast u.n) x := by
    have he : HasFDerivAt (fun y => contrast u.n y+1) (fderiv ℝ (contrast u.n) x) x :=
      (hd.differentiable one_ne_zero x).hasFDerivAt.add_const 1
    rw [contrast_add] at he
    exact he.fderiv
  refine ⟨?_,fun x y => by rw [hg,hg]; exact (hh x y).2⟩
  have he : ContDiff ℝ 1 (fun x => contrast u.n x+1) := hd.add contDiff_const
  rwa [contrast_add] at he

#print axioms raw_sobolev
#print axioms sobolev_limit
#print axioms sobolev_jets
end Helmholtz.HourD
end
