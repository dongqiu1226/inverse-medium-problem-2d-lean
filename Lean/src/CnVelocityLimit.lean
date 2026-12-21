import CnLegendre

/-!
Lemma 2.1, line 395. Pass through the varying Legendre maps on compact time windows. Moving time points are allowed, so pointwise velocity convergence is not substituted for uniform convergence.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


variable {m : Fn} {M : ℕ → Fn} {x : ℕ → State} {p : State}
variable {z : ℝ → State} {Z : ℕ → ℝ → State}

theorem lift_limit (hc : Continuous m) (hM : convergesC1 M m)
    (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun i ↦ lift (M i) (x i)) atTop (𝓝 (lift m p)) :=
  hx.fst_nhds.prodMk_nhds (((hM.evaluate hc hx.fst_nhds).div_const 2).smul hx.snd_nhds)

theorem project_limit (hc : Continuous m) (hp : ∀ x, 0 < m x) (hM : convergesC1 M m)
    (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun i ↦ project (M i) (x i)) atTop (𝓝 (project m p)) :=
  hx.fst_nhds.prodMk_nhds
    ((tendsto_const_nhds.div (hM.evaluate hc hx.fst_nhds) (hp _).ne').smul hx.snd_nhds)

theorem geodesic.cont (h : geodesic m z) : Continuous z := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (h t).1.continuousAt.prodMk (h t).2.continuousAt

theorem project_uniform (hc : Continuous m) (hp : ∀ x, 0 < m x) (hM : convergesC1 M m)
    (hz : Continuous z) (hu : UniformTime Z z) :
    UniformTime (fun i ↦ project (M i) ∘ Z i) (project m ∘ z) := by
  intro R hR ε hε
  by_contra hh
  obtain ⟨σ,hσ,hs⟩ := bad_indices (Eventually.of_forall (fun _ : ℕ ↦ True.intro)) hh
  have bad (i : ℕ) : ∃ t ∈ Icc (-R) R, ε <
      ‖project (M (σ i)) (Z (σ i) t) - project m (z t)‖ := by
    have h := (hs i).2
    push_neg at h
    obtain ⟨t,ht,hb⟩ := h
    exact ⟨t,abs_le.mp ht,hb⟩
  choose t ht hb using bad
  obtain ⟨s,_,τ,hτ,he⟩ := isCompact_Icc.tendsto_subseq ht
  let j := σ ∘ τ
  have hj : Tendsto j atTop atTop := hσ.comp hτ.tendsto_atTop
  have hu' : UniformTime (fun i ↦ Z (j i)) z := fun r hr δ hδ ↦
    hj.eventually (hu r hr δ hδ)
  have hm' : convergesC1 (fun i ↦ M (j i)) m :=
    fun δ hδ ↦ hj.eventually (hM δ hδ)
  have h₀ := project_limit hc hp hm' (hu'.together hz he)
  have h₁ : Continuous (project m ∘ z) :=
    hz.fst.prodMk ((continuous_const.div (hc.comp hz.fst)
      (fun t ↦ (hp _).ne')).smul hz.snd)
  have h₂ := (h₁.tendsto s).comp he
  have h₃ := (h₀.sub h₂).norm
  have ha : ‖project m (z s) - (project m ∘ z) s‖ < ε := by simpa using hε
  obtain ⟨i,hi⟩ := (h₃.eventually (Iio_mem_nhds ha)).exists
  exact (hb (τ i)).not_ge (le_of_lt hi)

theorem geodesic_stability (hf : CompleteFlow m) (hc : Continuous m)
    (hp : ∀ x, 0 < m x) (hd : Differentiable ℝ m)
    (hz : geodesic m z) (hM : convergesC1 M m)
    (hD : ∀ i, ContDiff ℝ 1 (M i)) (hP : ∀ i x, 0 < M i x)
    (hZ : ∀ i, geodesic (M i) (Z i))
    (h₀ : Tendsto (fun i ↦ Z i 0) atTop (𝓝 (z 0))) :
    UniformTime Z z := by
  have hx := hz.to_actual hp hd
  have hu := hf.2.2 _ hx M hM hD (fun i ↦ lift (M i) ∘ Z i)
    (fun i ↦ (hZ i).to_actual (hP i) ((hD i).differentiable one_ne_zero))
    (lift_limit hc hM h₀)
  have hq : Continuous (lift m ∘ z) :=
    hz.cont.fst.prodMk (((hc.comp hz.cont.fst).div_const 2).smul hz.cont.snd)
  have h := project_uniform hc hp hM hq hu
  intro R hR ε hε
  filter_upwards [h R hR ε hε] with i hi
  intro t ht
  simpa only [Function.comp_apply,project_lift hp,project_lift (hP i)] using hi t ht

#print axioms lift_limit
#print axioms project_limit
#print axioms geodesic.cont
#print axioms project_uniform
#print axioms geodesic_stability

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
