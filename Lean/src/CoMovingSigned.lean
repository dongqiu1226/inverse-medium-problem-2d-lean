import CoMovingJet

/-! Lemmas 2.2 and 4.5. Sequential continuity in the medium and smoothing
radius, including a positive limiting smoothing radius. The same subsequence
works simultaneously for the value and the full gradient. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Paper.SmoothFamily
open Helmholtz.Concentration
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (NearBall LocalPotential)
open Helmholtz.WaveWindow.Control
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
    {f : ℕ → Coef} {m : Coef} {D r : ℝ} {s : ℕ → ℝ}
    {x : ℕ → Plane} {z : Plane}

theorem moving_signed (hf : ∀ i, FirstBound (f i) D ∧ flatOutside (f i) 1)
    (hm : FirstBound m D ∧ flatOutside m 1) (hc : TendsOnThree f m)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (hs : Tendsto s atTop (𝓝 r))
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i ↦ mollify μ (s i) (f i) (x i)) atTop (𝓝 (mollify μ r m z)) ∧
    Tendsto (fun i ↦ fderiv ℝ (mollify μ (s i) (f i)) (x i)) atTop
      (𝓝 (fderiv ℝ (mollify μ r m) z)) := by
  have he (i : ℕ) := mollify_signed (hf i).1 μ (s i)
  have he' (i : ℕ) := signed_derivative (hf i).1 μ (s i)
  constructor
  · simp_rw [he,mollify_signed hm.1]
    refine signed_limit (D:=D) (fun i ↦ (hf i).1.cd.continuous)
      (fun i y ↦ by rw [Real.norm_eq_abs]; exact (hf i).1.bound _) ?_ μ hs hx
    intro y w hy
    exact (moving_jet (fun i ↦ (hf i).2) hm.2 hc hm.1.cd hy).1
  · simp_rw [he',signed_derivative hm.1]
    refine signed_limit (D:=D) (fun i ↦ (hf i).1.cd.continuous_fderiv one_ne_zero)
      (fun i ↦ (hf i).1.grad) ?_ μ hs hx
    intro y w hy
    exact (moving_jet (fun i ↦ (hf i).2) hm.2 hc hm.1.cd hy).2

theorem uniform_from_moving (hm : ContDiff ℝ 1 m)
    (h : ∀ {j : ℕ → ℕ}, Tendsto j atTop atTop →
      ∀ {x : ℕ → Plane} {z : Plane}, Tendsto x atTop (𝓝 z) →
        Tendsto (fun i ↦ f (j i) (x i)) atTop (𝓝 (m z)) ∧
        Tendsto (fun i ↦ fderiv ℝ (f (j i)) (x i)) atTop (𝓝 (fderiv ℝ m z))) :
    TendsOnThree f m := by
  intro ε he
  rw [eventually_atTop]
  by_contra! hh
  have hex (i : ℕ) : ∃ j ≥ i, ∃ y : Plane, ‖y‖ ≤ 3 ∧
      ¬(|f j y - m y| ≤ ε ∧ ‖fderiv ℝ (f j) y - fderiv ℝ m y‖ ≤ ε) := by
    obtain ⟨j,hj,hj'⟩ := hh i
    refine ⟨j,hj,?_⟩
    by_contra hbad
    exact hj' fun y hy ↦ by_contradiction fun hno ↦ hbad ⟨y,hy,hno⟩
  choose j hj x hx hn using hex
  have hb (i : ℕ) : x i ∈ closedBall (0:Plane) 3 := by simpa using hx i
  obtain ⟨y,_,φ,hφ,hx'⟩ := (isCompact_closedBall (0:Plane) 3).tendsto_subseq hb
  have hj' : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  obtain ⟨h₁,h₂⟩ := h (hj'.comp hφ.tendsto_atTop) hx'
  have h₃ := h₁.dist ((hm.continuous.tendsto _).comp hx')
  have h₄ := h₂.dist (((hm.continuous_fderiv one_ne_zero).tendsto _).comp hx')
  rw [dist_self] at h₃ h₄
  obtain ⟨i,hi,hi'⟩ := ((h₃.eventually (gt_mem_nhds he)).and
    (h₄.eventually (gt_mem_nhds he))).exists
  rw [Real.dist_eq] at hi
  rw [dist_eq_norm] at hi'
  exact hn (φ i) ⟨hi.le,hi'.le⟩

theorem signed_converges (hf : ∀ i, FirstBound (f i) D ∧ flatOutside (f i) 1)
    (hm : FirstBound m D ∧ flatOutside m 1) (hc : TendsOnThree f m)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (hs : Tendsto s atTop (𝓝 r)) :
    TendsOnThree (fun i ↦ mollify μ (s i) (f i)) (mollify μ r m) := by
  apply uniform_from_moving (signed_smooth hm.1 μ r)
  intro j hj x z hx
  exact moving_signed (f:=f ∘ j) (fun i ↦ hf (j i)) hm (Tends_subseq hc hj)
    μ (hs.comp hj) hx

#print axioms moving_signed
#print axioms uniform_from_moving
#print axioms signed_converges
end Helmholtz.Paper.SmoothFamily
end
