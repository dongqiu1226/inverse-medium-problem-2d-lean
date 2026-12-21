import CnIntegralLimit

/-!
Appendix A, lines 2699–2724. Pass to the actual Hamilton equation under uniform convergence of coefficients and their first derivatives. In particular the limit need not have Lipschitz first derivatives.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

def output (m : Fn) (E : ℝ) (Z : ℝ → State) (t : ℝ) := rhs m E (Z t)
def shell (m : Fn) (E : ℝ) (z : State) := ‖z.2‖^2 = E*m z.1

variable {m : Fn} {M : ℕ → Fn} {C B E : ℝ} {e : ℕ → ℝ}
variable {Z : ℕ → ℝ → State} {z : ℝ → State}

theorem gradient_limit (hd : ContDiff ℝ 1 m) (h : convergesC1 M m)
    {X : ℕ → Plane} {x : Plane} (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun i ↦ fderiv ℝ (M i) (X i)) atTop (𝓝 (fderiv ℝ m x)) := by
  have hg := ((hd.continuous_fderiv one_ne_zero).tendsto x).comp hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/2 := half_pos hε
  filter_upwards [h _ hp,Metric.tendsto_nhds.mp hg _ hp] with i hi hj
  apply (dist_triangle _ (fderiv ℝ m (X i)) _).trans_lt
  have hu := (hi (X i)).2
  exact (add_lt_add_of_le_of_lt (by rw [dist_eq_norm]; exact hu) hj).trans_eq (add_halves ε)

theorem force_limit (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : convergesC1 M m)
    {X : ℕ → Plane} {x : Plane} (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun i ↦ force (M i) (X i)) atTop (𝓝 (force m x)) := by
  have he := h.evaluate hd.continuous hx
  have hq := gradient_limit hd h hx
  have hv (j : Fin 2) : Tendsto (fun i ↦ force (M i) (X i) j) atTop (𝓝 (force m x j)) := by
    simp_rw [force_component]
    exact (tendsto_const_nhds.div he (hm.pos _).ne').mul (((ContinuousLinearMap.apply ℝ ℝ (basis j)).continuous.tendsto _).comp hq)
  have h₀ := (hv 0).smul (tendsto_const_nhds (x := basis 0))
  have h₁ := (hv 1).smul (tendsto_const_nhds (x := basis 1))
  have he' (v : Plane) : (v 0) • basis 0 + (v 1) • basis 1 = v := pair_coordinates _
  simpa only [he'] using h₀.add h₁

theorem rhs_limit (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : convergesC1 M m)
    (he : Tendsto e atTop (𝓝 E)) {W : ℕ → State} {w : State} (hw : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun i ↦ rhs (M i) (e i) (W i)) atTop (𝓝 (rhs m E w)) := by
  have ha := h.evaluate hd.continuous hw.fst_nhds
  have hb := force_limit hm hd h hw.fst_nhds
  exact ((tendsto_const_nhds.div ha (hm.pos _).ne').smul hw.snd_nhds).prodMk_nhds
    (he.smul hb)

theorem shell_limit (hd : ContDiff ℝ 1 m) (h : convergesC1 M m)
    (he : Tendsto e atTop (𝓝 E)) {W : ℕ → State} {w : State} (hw : Tendsto W atTop (𝓝 w))
    (hs : ∀ i, shell (M i) (e i) (W i)) : shell m E w := by
  have ha := hw.snd_nhds.norm.pow 2
  have hb := he.mul (h.evaluate hd.continuous hw.fst_nhds)
  exact tendsto_nhds_unique (ha.congr' (Eventually.of_forall hs)) hb

theorem Defect.frozen (hD : Defect Z (fun i ↦ output (M i) (e i) (Z i)) B)
    (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : convergesC1 M m)
    (he : Tendsto e atTop (𝓝 E)) (hc : Continuous z) (hz : UniformTime Z z) :
    Frozen m E (fun t ↦ (z t).1) (fun t ↦ (z t).2) := by
  have hr (s : ℝ) := rhs_limit hm hd h he (hz.evaluate s)
  have hv : Continuous (output m E z) := (rhs_cont hm hd E).comp hc
  have ha : z = fun t ↦ z 0 + prim (output m E z) t := funext (hD.limit hz hr)
  intro t
  have hu : HasDerivAt z (output m E z t) t :=
    ((prim_deriv hv t).const_add (z 0)).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun ha))
  exact ⟨hu.fst,hu.snd⟩

theorem Defect.subsolution (hD : Defect Z (fun i ↦ output (M i) (e i) (Z i)) B)
    (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : convergesC1 M m)
    (he : Tendsto e atTop (𝓝 E)) (hs : ∀ i, shell (M i) (e i) (Z i 0)) :
    ∃ (σ : ℕ → ℕ) (z : ℝ → State), StrictMono σ ∧ Continuous z ∧
      UniformTime (fun i ↦ Z (σ i)) z ∧ shell m E (z 0) ∧
      solves m (fun t ↦ (z t).1) (fun t ↦ (z t).2) := by
  obtain ⟨σ,z,hσ,hc,hz⟩ := hD.compact
  have ha := h.restrict hσ
  have hb : Tendsto (fun i ↦ e (σ i)) atTop (𝓝 E) := he.comp hσ.tendsto_atTop
  have hq := shell_limit hd ha hb (hz.evaluate 0) (fun i ↦ hs (σ i))
  have hf := (hD.restrict hσ).frozen hm hd ha hb hc hz
  exact ⟨σ,z,hσ,hc,hz,hq,hf.solves hm (hd.differentiable one_ne_zero) hq⟩

theorem excludes_bounded (hD : Defect Z (fun i ↦ output (M i) 1 (Z i)) B)
    (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : convergesC1 M m)
    (hs : ∀ i, shell (M i) 1 (Z i 0)) {R : ℝ}
    (hl : leaves m R) (hb : ∀ i t, ‖(Z i t).1‖ ≤ R) : False := by
  obtain ⟨σ,z,hσ,hc,hz,hq,hu⟩ := hD.subsolution hm hd h
    (show Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds) hs
  have hi (t : ℝ) : ‖(z t).1‖ ≤ R :=
    le_of_tendsto (hz.evaluate t).fst_nhds.norm (Eventually.of_forall (fun i ↦ hb (σ i) t))
  have he : energy m (fun t ↦ (z t).1) (fun t ↦ (z t).2) 0 = 1 :=
    (div_eq_iff (hm.pos _).ne').mpr hq
  obtain ⟨t,_,ht⟩ := hl _ _ hu he (hi 0)
  exact (not_lt.mpr (hi t)) ht

#print axioms gradient_limit
#print axioms force_limit
#print axioms rhs_limit
#print axioms shell_limit
#print axioms Defect.frozen
#print axioms Defect.subsolution
#print axioms excludes_bounded

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
