import Helmholtz.P1S5JointSpatial
import Helmholtz.P1S5Symbol

/-!
Class C. Lemma 5.9, source/main.tex 3082–3112.
Mixed differentiability of a finite angular stack of spatial
symbols in the joint physical and angular variables.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000


def Tower (A : Set Plane) (N : ℕ) (p : ℝ) (f : ℕ → ScaledField) :=
  (∀ k ≤ N+1, Symbol A N (p-(k:ℝ)) (f k)) ∧
  ∀ k ≤ N, ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 → ∀ t,
    HasDerivAt (f k h z) (f (k+1) h z t) t

variable {A : Set Plane} {p h : ℝ} {N : ℕ} {f : ℕ → ScaledField}
  {z : Plane} {t : ℝ}

theorem Tower.turn (hf : Tower A (N+1) p f) :
    Tower A N (p-1) (fun j => f (j+1)) := by
  constructor
  · intro k hk
    have h := (hf.1 (k+1) (by omega)).weaken
    rw [show p-1-(k:ℝ) = p-((k+1:ℕ):ℝ) by push_cast;ring]
    exact h
  exact fun k hk => hf.2 (k+1) (by omega)

theorem Tower.coord (hf : Tower A (N+1) p f) (i : Fin 2) :
    Tower A N (p-1) (fun j => part i (f j)) := by
  constructor
  · intro k hk
    rw [show p-1-(k:ℝ) = p-(k:ℝ)-1 by ring]
    exact (hf.1 k (by omega)).next i
  intro k hk h hh z hz t
  exact ((hf.1 k (by omega)).base.1 h hh z hz).angle
    ((hf.1 (k+1) (by omega)).base.1 h hh z hz)
    ((near_unit hz).mono (fun u hu => hf.2 k (by omega) h hh u hu)) (basisVec i) t

theorem Tower.diff (hf : Tower A N p f) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (t : ℝ) :
    HasFDerivAt (fun q : JointPoint => f 0 h q.1 q.2)
      (jointD (f 0 h) (f 1 h) (z,t)) (z,t) :=
  joint_spatial ((hf.1 0 (by omega)).base.1 h hh z hz) (hf.2 0 (by omega) h hh z hz t)

theorem Tower.smooth (hf : Tower A N p f) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (t : ℝ) :
    ContDiffAt ℝ N (fun q : JointPoint => f 0 h q.1 q.2) (z,t) := by
  induction N generalizing f p with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    refine ⟨{q : JointPoint | ‖q.1‖ < 1},
      (continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hz)),?_⟩
    exact fun q hq => (hf.diff hh hq q.2).continuousAt.continuousWithinAt
  | succ N ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨jointD (f 0 h) (f 1 h),?_,?_⟩
    · have hu : ∀ᶠ q : JointPoint in 𝓝 (z,t), ‖q.1‖ < 1 :=
        continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hz)
      exact ⟨{q : JointPoint | ‖q.1‖ < 1},hu,fun q hq => hf.diff hh hq q.2⟩
    exact (((axisMap 0).contDiff.contDiffAt.comp _ (ih (hf.coord 0))).add
      ((axisMap 1).contDiff.contDiffAt.comp _ (ih (hf.coord 1)))).add
        (turnMap.contDiff.contDiffAt.comp _ (ih hf.turn))

#print axioms Tower.turn
#print axioms Tower.coord
#print axioms Tower.diff
#print axioms Tower.smooth
end Helmholtz.P1S5Flow
end
