import GeRayCritical

/-!
Appendix B.2, lines 2952–2987. Classification A/C.
Constant directional derivatives in an open neighborhood. The second
derivative is symmetric for a C² map, also for real differentiation
with values in the complex plane.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def NearC (J : ℕ) (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ J f y

def axis (f : E → F) (v : E) (x : E) := fderiv ℝ f x v

def axisN (f : E → F) (v : E) : ℕ → E → F
  | 0 => f
  | n+1 => axis (axisN f v n) v

variable {f : E → F} {g : F → G} {x : E} {J n : ℕ}

theorem NearC.at_point (hf : NearC J f x) : ContDiffAt ℝ J f x :=
  Filter.Eventually.self_of_nhds hf

theorem NearC.around (hf : NearC J f x) : ∀ᶠ y in 𝓝 x, NearC J f y :=
  eventually_eventually_nhds.mpr hf

theorem NearC.mono (hf : NearC J f x) (hn : n ≤ J) : NearC n f x := by
  filter_upwards [hf] with y hy
  exact hy.of_le (by exact_mod_cast hn)

theorem NearC.diff (hf : NearC J f x) (hn : 1 ≤ J) : DifferentiableAt ℝ f x :=
  hf.at_point.differentiableAt (by exact_mod_cast (show J ≠ 0 by omega))

theorem NearC.from_open {s : Set E} (hf : ContDiffOn ℝ J f s) (hs : IsOpen s)
    (hx : x ∈ s) : NearC J f x := by
  filter_upwards [hs.mem_nhds hx] with y hy
  exact (hf y hy).contDiffAt (hs.mem_nhds hy)

theorem NearC.comp (hg : NearC J g (f x)) (hf : NearC J f x) :
    NearC J (fun y => g (f y)) x := by
  filter_upwards [hf,hf.at_point.continuousAt.tendsto.eventually hg] with y hy hz
  exact hz.comp y hy

theorem NearC.of_contDiff (hf : ContDiff ℝ J f) (x : E) : NearC J f x :=
  Filter.Eventually.of_forall fun _ => hf.contDiffAt

theorem NearC.congr {f' : E → F} (hf : NearC J f x) (he : f' =ᶠ[𝓝 x] f) :
    NearC J f' x := by
  filter_upwards [hf,eventually_eventually_nhds.mpr he] with y hy hy'
  exact hy.congr_of_eventuallyEq hy'

theorem NearC.axis_at (hf : NearC J f x) (v : E) (hn : n+1 ≤ J) :
    NearC n (axis f v) x := by
  filter_upwards [hf] with y hy
  have hd : ContDiffAt ℝ n (fderiv ℝ f) y :=
    hy.fderiv_right (by exact_mod_cast hn)
  exact hd.clm_apply contDiffAt_const

theorem NearC.iterate (hf : NearC J f x) (v : E) {m : ℕ} (hn : m+n ≤ J) :
    NearC m (axisN f v n) x := by
  induction n generalizing m with
  | zero => exact hf.mono (by omega)
  | succ n ih =>
    exact (ih (m := m+1) (by omega)).axis_at v le_rfl

theorem axis_congr {f' : E → F} (he : f =ᶠ[𝓝 x] f') (v : E) :
    axis f v x = axis f' v x := by
  rw [axis,axis,he.fderiv_eq]

theorem iterate_congr {f' : E → F} (he : f =ᶠ[𝓝 x] f') (v : E) (n : ℕ) :
    axisN f v n =ᶠ[𝓝 x] axisN f' v n := by
  induction n with
  | zero => exact he
  | succ n ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    exact axis_congr hy v

theorem axis_second (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : E) :
    axis (axis f v) w x = fderiv ℝ (fderiv ℝ f) x w v := by
  have hv : HasFDerivAt (fun _ : E => v) (0 : E →L[ℝ] E) x := hasFDerivAt_const _ _
  have hd := hf.hasFDerivAt.clm_apply hv
  change fderiv ℝ (fun y => fderiv ℝ f y v) x w = _
  rw [hd.fderiv]
  simp

theorem NearC.interchange (hf : NearC J f x) (hn : 2 ≤ J) (v w : E) :
    axis (axis f v) w x = axis (axis f w) v x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.at_point.fderiv_right (by exact_mod_cast hn)
  have h := hd.differentiableAt one_ne_zero
  rw [axis_second h,axis_second h]
  exact hf.at_point.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast hn) w v

theorem NearC.commute (hf : NearC J f x) (hn : n+1 ≤ J) (v w : E) :
    axis (axisN f v n) w x = axisN (axis f w) v n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hh : NearC 2 (axisN f v n) x := hf.iterate v (by omega)
    simp only [axisN]
    rw [hh.interchange le_rfl]
    apply axis_congr
    filter_upwards [hf.around] with y hy
    exact ih hy (by omega)

#print axioms NearC.at_point
#print axioms NearC.around
#print axioms NearC.mono
#print axioms NearC.diff
#print axioms NearC.from_open
#print axioms NearC.comp
#print axioms NearC.of_contDiff
#print axioms NearC.congr
#print axioms NearC.axis_at
#print axioms NearC.iterate
#print axioms axis_congr
#print axioms iterate_congr
#print axioms axis_second
#print axioms NearC.interchange
#print axioms NearC.commute
end Helmholtz.Concentration.BTwo.Ge
end
