import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Lemma 6.3, lines 2513–2555. Class C. The flow composition law follows
from the equation itself, by local Lipschitz uniqueness and continuation. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : E → E}

theorem autonomous_unique (hv : ContDiff ℝ ∞ v) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (v (f t)) t)
    (hg : ∀ t, HasDerivAt g (v (g t)) t)
    (he : f 0 = g 0) : f = g := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hopen : IsOpen {t | f t = g t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change f t = g t at ht
    have hv' : ContDiffAt ℝ 1 v (f t) := (contDiff_infty.mp hv 1).contDiffAt
    obtain ⟨K,s,hs,hl⟩ := hv'.exists_lipschitzOnWith
    have hs' : s ∈ 𝓝 (g t) := ht ▸ hs
    exact ODE_solution_unique_of_eventually (v:=fun _ => v) (s:=fun _ => s)
      (Eventually.of_forall (fun _ => hl))
      (((hf t).continuousAt.eventually (eventually_mem_set.mpr hs)).mono (fun u hu => ⟨hf u,hu⟩))
      (((hg t).continuousAt.eventually (eventually_mem_set.mpr hs')).mono (fun u hu => ⟨hg u,hu⟩))
      ht
  have hh : IsClopen {t | f t = g t} := ⟨isClosed_eq hfc hgc,hopen⟩
  funext t
  exact (show t ∈ {t | f t = g t} by rw [hh.eq_univ ⟨0,he⟩];exact mem_univ _)

theorem autonomous_group {φ : ℝ → E → E} (hv : ContDiff ℝ ∞ v)
    (init : ∀ x, φ 0 x = x) (ode : ∀ t x, HasDerivAt (fun s => φ s x) (v (φ t x)) t)
    (t u : ℝ) (x : E) : φ t (φ u x) = φ (u+t) x := by
  have hd (w : ℝ) : HasDerivAt (fun s => φ (u+s) x) (v (φ (u+w) x)) w := by
    simpa only [Function.comp_def,one_smul] using
      (ode (u+w) x).scomp w ((hasDerivAt_id' w).const_add u)
  have he : φ 0 (φ u x) = φ (u+0) x := by rw [init,add_zero]
  exact congrFun (autonomous_unique hv (fun w => ode w (φ u x)) hd he) t

#print axioms autonomous_unique
#print axioms autonomous_group
end Helmholtz.Instability.P1Flow

