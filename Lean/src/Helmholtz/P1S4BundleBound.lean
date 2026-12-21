import Helmholtz.P1S4Bundled

/-! Lemma 4.2, lines 895–898, C. The norm of every derivative
of a continuous family is controlled by the same uniform bound on
its scalar or Banach-valued slices. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Helmholtz.P1S4Bundle
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set F} [CompactSpace K] {f : E → F → G}

theorem evaluate (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (n : ℕ) (x : E) (y : K) (v : Fin n → E) :
    (iteratedFDeriv ℝ n (bundle K f hf.continuous) x v) y =
      iteratedFDeriv ℝ n (fun z => f z y) x v := by
  let L : C(K,G) →L[ℝ] G := ContinuousMap.evalCLM ℝ y
  have he := L.iteratedFDeriv_comp_left ((finite (K:=K) hf n).contDiffAt (x:=x)) le_rfl
  exact (congrArg (fun A => A v) he).symm

theorem bound (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (n : ℕ) (x : E) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ y ∈ K, ‖iteratedFDeriv ℝ n (fun z => f z y) x‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (bundle K f hf.continuous) x‖ ≤ A := by
  apply ContinuousMultilinearMap.opNorm_le_bound ha
  intro v
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  rw [evaluate hf]
  exact ((iteratedFDeriv ℝ n (fun z => f z y) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hb y y.property) (by positivity))

#print axioms evaluate
#print axioms bound
end Helmholtz.P1S4Bundle
end
