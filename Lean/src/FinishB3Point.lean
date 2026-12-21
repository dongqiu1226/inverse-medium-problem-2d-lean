import FinishB3Axis

/-! Mixed derivatives without loss in the order of differentiation.
Specializing one slot of the derivative to a unit vector preserves the
whole bound on the remaining slots. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.Stationary (Controlled)
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1024

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n j : ℕ} {C D : ℝ} {f g : E → F} {x : E}

structure AtCost (n : ℕ) (C : ℝ) (f : E → F) (x : E) : Prop where
  smooth : ContDiffAt ℝ n f x
  bound : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C

theorem AtCost.drop (h : AtCost n C f x) (hj : j ≤ n) : AtCost j C f x :=
  ⟨h.smooth.of_le (by exact_mod_cast hj),fun i hi => h.bound i (hi.trans hj)⟩

theorem AtCost.congr (h : AtCost n C f x) (he : g =ᶠ[𝓝 x] f) : AtCost n C g x :=
  ⟨h.smooth.congr_of_eventuallyEq he,fun j hj => by
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]; exact h.bound j hj⟩

theorem AtCost.value (h : AtCost n C f x) : ‖f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (by omega)

theorem AtCost.diff (h : AtCost (n+1) C f x) : DifferentiableAt ℝ f x :=
  h.smooth.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)

theorem AtCost.derivative (h : AtCost (n+1) C f x) : AtCost n C (fderiv ℝ f) x := by
  refine ⟨h.smooth.fderiv_right (by simp),?_⟩
  intro j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bound _ (by omega)

theorem AtCost.linear (h : AtCost n C f x) (T : F →L[ℝ] G) (ht : ‖T‖ ≤ 1) :
    AtCost n C (fun y => T (f y)) x := by
  refine ⟨T.contDiff.contDiffAt.comp x h.smooth,?_⟩
  intro i hi
  exact (T.norm_iteratedFDeriv_comp_left h.smooth (n:=i) (by exact_mod_cast hi)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (h.bound i hi))

def direct (v : E) (f : E → F) (x : E) := fderiv ℝ f x v

theorem AtCost.direct (h : AtCost (n+1) C f x) {v : E} (hv : ‖v‖ ≤ 1) :
    AtCost n C (Uniform.direct v f) x := by
  apply h.derivative.linear (ContinuousLinearMap.apply ℝ F v)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  rw [one_mul]
  exact (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

theorem direct_apply {v w : E} (h : DifferentiableAt ℝ (fderiv ℝ f) x) :
    direct v (direct w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have he := (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x h.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] F => L v) he.fderiv

theorem direct_commute (h : ContDiffAt ℝ 2 f x) (v w : E) :
    direct v (direct w f) x = direct w (direct v f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  rw [direct_apply hd,direct_apply hd]
  exact h.isSymmSndFDerivAt (by norm_num) v w

def alongTime (f : Site → F) (x : Plane) (t : ℝ) := f (x,t)

theorem time_diff {f : Site → F} {x : Plane} {t : ℝ} (h : DifferentiableAt ℝ f (x,t)) :
    HasDerivAt (alongTime f x) (direct (0,1) f (x,t)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

theorem controlled_section {f : Site → F} {x : Plane}
    (h : ∀ t, AtCost n C f (x,t)) : Controlled n C (alongTime f x) := by
  induction n generalizing f with
  | zero =>
    rw [Controlled]
    exact ⟨continuous_iff_continuousAt.mpr fun t => (h t).smooth.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id),fun t => (h t).value⟩
  | succ n ih =>
    have ht := fun t => time_diff (h t).diff
    rw [Controlled]
    refine ⟨fun t => (ht t).differentiableAt,ih (fun t => (h t).drop (by omega)),?_⟩
    rw [show deriv (alongTime f x) = alongTime (direct (0,1) f) x from
      funext fun t => (ht t).deriv]
    exact ih (fun t => (h t).direct (by simp [Prod.norm_def]))

end Helmholtz.Simple.Upper.Uniform
end
