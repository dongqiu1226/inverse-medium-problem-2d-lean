import GeAlongMetric

/-!
Appendix B.2, lines 2991–2999. Classification A/C.
One time derivative can be taken after the N parameter derivatives.
The endpoints only need continuity. The identity for the acceleration
is used exclusively on the open time interval.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def timeVec : Time := (1,0)
def paramVec : Time := (0,1)
def timeLine (u : ℝ) : ℝ → Time := fun t ↦ (t,u)
def paramLine (t : ℝ) : ℝ → Time := fun u ↦ (t,u)

theorem time_straight (u : ℝ) : Straight (timeLine u) timeVec :=
  fun t ↦ (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)

theorem param_straight (t : ℝ) : Straight (paramLine t) paramVec :=
  fun u ↦ (hasDerivAt_const _ _).prodMk (hasDerivAt_id' u)

def momentAt (f : Multiplier) (s : ℝ) (n : ℕ) (t : ℝ) := rc (f t) s n

def evolves (f g : Multiplier) := ∀ t ∈ interiorTime, ∀ u ∈ Window,
  HasDerivAt (fun v ↦ f v u) (g t u) t

variable {f g : Multiplier} {N n : ℕ} {t s : ℝ}

theorem RayC.parameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ → ℝ → E} (h : RayC N r) (ht : t ∈ seg) (hs : s ∈ Window) :
    NearC N (r t) s :=
  (h t ht s hs).comp (NearC.of_contDiff
    (show ContDiff ℝ N (paramLine t) from contDiff_const.prodMk contDiff_id) s)

theorem time_variation (hc : NearC N (track f) (t,s)) (hn : n+1 ≤ N) :
    HasDerivAt (momentAt f s n)
      (axisN (axis (track f) timeVec) paramVec n (t,s) / (n.factorial:ℝ)) t := by
  have h₁ : NearC 1 (axisN (track f) paramVec n) (t,s) := hc.iterate _ (by omega)
  have h₂ := line_derivative (t := t) (time_straight s) (h₁.diff le_rfl)
  have h₃ := h₂.div_const (n.factorial:ℝ)
  simp only [timeLine] at h₃
  rw [hc.commute hn paramVec timeVec] at h₃
  apply h₃.congr_of_eventuallyEq
  filter_upwards [((time_straight s) t).continuousAt.eventually hc.around] with r hr
  unfold momentAt rc
  exact congrArg (fun v : ℝ ↦ v / (n.factorial:ℝ))
    (line_iterate (f := track f) (t := s) (param_straight r) hr (by omega : n ≤ N))

theorem moment_continuous (hf : RayC N f) (hs : s ∈ Window) (hn : n+1 ≤ N) :
    ContinuousOn (momentAt f s n) seg :=
  fun t ht ↦ (time_variation (hf _ ht _ hs) hn).continuousAt.continuousWithinAt

theorem evolves.axis_eq (he : evolves f g) (hf : RayC N f) (hN : 1 ≤ N)
    (ht : t ∈ interiorTime) (hs : s ∈ Window) :
    axis (track f) timeVec =ᶠ[𝓝 (t,s)] track g := by
  have hop : IsOpen (interiorTime ×ˢ Window) := isOpen_Ioo.prod isOpen_Ioo
  filter_upwards [hop.mem_nhds (show (t,s) ∈ interiorTime ×ˢ Window from ⟨ht,hs⟩)]
    with y hy
  exact (line_derivative (f := track f) (t := y.1) (time_straight y.2)
    ((hf _ (inside hy.1) _ hy.2).diff hN)).unique (he _ hy.1 _ hy.2)

theorem evolves.rate (he : evolves f g) (hf : RayC N f) (hn : n+1 ≤ N)
    (ht : t ∈ interiorTime) (hs : s ∈ Window) :
    HasDerivAt (momentAt f s n) (momentAt g s n t) t := by
  have hc := hf _ (inside ht) _ hs
  have ha := he.axis_eq hf (by omega) ht hs
  have hg := (hc.axis_at timeVec hn).congr ha.symm
  have hd := time_variation hc hn
  have hu := (iterate_congr ha paramVec n).eq_of_nhds
  have hq := line_iterate (f := track g) (t := s) (param_straight t) hg le_rfl
  simp only [paramLine] at hq
  rw [hu,← hq] at hd
  exact hd

#print axioms time_straight
#print axioms param_straight
#print axioms RayC.parameter
#print axioms time_variation
#print axioms moment_continuous
#print axioms evolves.axis_eq
#print axioms evolves.rate
end Helmholtz.Concentration.BTwo.Ge
end
