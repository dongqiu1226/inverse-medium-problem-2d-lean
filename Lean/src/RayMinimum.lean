import RayComparison

/- Every admissible path has length at least twice the flight time.
There is no bound imposed on the speed of the competing path. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

open BTwo
variable {m : Plane → ℝ} {X P γ : ℝ → Plane} {T : ℝ}

theorem comparison_continuous (h : solves m X P) (hγ : path (X 0) (X T) γ)
    {s : ℝ → ℝ} (hs : Continuous s) :
    ContinuousOn (comparison X P γ T s) seg := by
  have hx : Continuous X := continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
  have hp : Continuous P := continuous_iff_continuousAt.mpr fun t => by
    obtain ⟨v,hv,_⟩ := (h t).2
    exact hv.continuousAt
  have hg := hγ.1.continuousOn
  have ht : Continuous (fun t => T*s t) := continuous_const.mul hs
  have hy := hg.sub (hx.comp ht).continuousOn
  exact (continuousOn_const.mul ((hp.comp ht).continuousOn.inner hy)).sub
    ((hs.continuousOn.mul (hy.norm.pow 2)).div_const 8)

theorem interval_increase {f : ℝ → ℝ} (hc : ContinuousOn f seg)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : f 0 ≤ f 1 := by
  have hp : interior seg = Ioo (0:ℝ) 1 := interior_Icc
  have hd : DifferentiableOn ℝ f (interior seg) := by
    rw [hp]
    intro t ht
    obtain ⟨v,hv,_⟩ := h t ht
    exact hv.differentiableAt.differentiableWithinAt
  have hb : ∀ t ∈ interior seg, 0 ≤ deriv f t := by
    rw [hp]
    intro t ht
    obtain ⟨v,hv,hn⟩ := h t ht
    rwa [hv.deriv]
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hd hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

theorem lower_cost_eps (hm : Coefficient m 2) (hl : ∀ x, 1/2 ≤ m x)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hD : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (h : solves m X P) (he : energy m X P 0 = 1) (ht : T ∈ Ioc (0:ℝ) 2)
    (hγ : path (X 0) (X T) γ) {ε : ℝ} (hε : 0 < ε) :
    2*T ≤ (∫ t in (0:ℝ)..1, cost m γ t) + ε := by
  let l := cost m γ
  let L := (∫ t in (0:ℝ)..1, l t) + ε
  let s := normalized l ε
  obtain ⟨hL,hc,h₀,h₁,hmap,hd⟩ := normalized_speed
    (cost_continuous hm.diff.continuous hγ) (fun t _ => cost_nonnegative m γ t) hε
  let F := fun t => (L^2-4*T^2)*s t - comparison X P γ T s t
  have hF : ContinuousOn F seg :=
    (continuousOn_const.mul hc.continuousOn).sub (comparison_continuous h hγ hc)
  have hv (t : ℝ) (h' : t ∈ Ioo (0:ℝ) 1) :
      ∃ v, HasDerivAt F v t ∧ 0 ≤ v := by
    have hseg : t ∈ seg := ⟨h'.1.le,h'.2.le⟩
    have hp : 0 ≤ l t := cost_nonnegative m γ t
    have hpos : 0 < (l t+ε)/L := div_pos (add_pos_of_nonneg_of_pos hp hε) hL
    have heq : m (γ t)*‖velocity γ t‖^2 = (l t)^2 := by
      rw [show l t = Real.sqrt (m (γ t))*‖velocity γ t‖ from rfl,mul_pow,
        Real.sq_sqrt (hm.pos _).le]
    have hb : m (γ t)*‖velocity γ t‖^2 ≤ (L*((l t+ε)/L))^2 := by
      have hL' : 0 < L := hL
      rw [heq,show L*((l t+ε)/L) = l t+ε by field_simp]
      exact pow_le_pow_left₀ hp (le_add_of_nonneg_right hε.le) _
    exact calibration_step hm hl hf hD h he ht (hd t hseg)
      (interior_velocity hγ h') (hmap hseg) hpos hb
  have huo := interval_increase hF hv
  have hs : s 0 = 0 := h₀
  have hs' : s 1 = 1 := h₁
  have hv₀ : comparison X P γ T s 0 = 0 := by
    simp [comparison,hs,hγ.2.1]
  have hv₁ : comparison X P γ T s 1 = 0 := by
    simp [comparison,hs',hγ.2.2.1]
  simp only [F,hs,hs',hv₀,hv₁,mul_zero,mul_one,sub_zero] at huo
  change 2*T ≤ L
  exact le_of_sq_le_sq (by linarith) (le_of_lt hL)

theorem lower_cost (hm : Coefficient m 2) (hl : ∀ x, 1/2 ≤ m x)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hD : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (h : solves m X P) (he : energy m X P 0 = 1) (ht : T ∈ Ioc (0:ℝ) 2)
    {L : ℝ} (hL : L ∈ values m (X 0) (X T)) : 2*T ≤ L := by
  obtain ⟨γ,hg,h₀,h₁,hmap,rfl⟩ := hL
  by_contra! hbad
  let ε := (2*T-(∫ t in (0:ℝ)..1, cost m γ t))/2
  have hε : 0 < ε := by unfold ε; linarith
  have hi := lower_cost_eps hm hl hf hD h he ht (γ := γ) ⟨hg,h₀,h₁,hmap⟩ hε
  unfold ε at hi
  linarith

#print axioms comparison_continuous
#print axioms interval_increase
#print axioms lower_cost_eps
#print axioms lower_cost
end Helmholtz.Concentration.Virial
end
