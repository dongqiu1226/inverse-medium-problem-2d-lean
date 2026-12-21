import P1S5SpatialAction
import P1S5Phase
import Helmholtz.P1S5SpatialGraph

/-!
Class C. Lemma 5.9, source/main.tex 3050–3058, 3092–3112.
The original angular reserve suffices for spatial differentiation
of the entire recursive list. One extra angular derivative is used
by projection, and one by the nonlinear field.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000

open Helmholtz.Concentration.MetricPair Helmholtz.P1S5Cone Set

variable {G : Plane → ℂ} {κ h m B : ℝ} {J n j q : ℕ} {F : Family}
    {z : Plane} {U : ListField}

theorem unit_event (hz : ‖z‖ < 1) : ∀ᶠ u in 𝓝 z, ‖u‖ ≤ 1 :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono
    (fun _ h => le_of_lt h)

theorem Built.local_graph (hu : Built G κ m B J F U)
    (hz : ‖z‖ < 1) (hh : h ∈ Ioc 0 1) (hj : j < J) (hq : q ≤ retained J j) :
    ∀ᶠ u in 𝓝 z, Graph (U h u j q) (U h u j (q+1)) := by
  filter_upwards [unit_event hz] with u hy
  exact ((hu h hh u hy).2 j hj).1 q hq

theorem Built.spatial_list (hu : Built G κ m B J F U)
    (hz : ‖z‖ < 1) (hh : h ∈ Ioc 0 1)
    (ha : SData z (datum G κ h m) (3*J)) (hf : MapsSpatial F)
    (hn : n < J) (hq : q ≤ retained J n+1) :
    Spatial z (fun u => asReal (U h u n q)) := by
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    have hx : SJet z (fun u => lowerJet (U h u) n) (required J n) := by
      intro j r hr
      by_cases hj : j < n
      · have hs := allowed hn hj hr
        have hj' : j < J := hj.trans hn
        have hl := ih j hj hj' (q:=r) (by omega)
        have hk := ih j hj hj' (q:=r+1) (by omega)
        have hp := spatial_project hl hk (hu.local_graph hz hh hj' hs) false
        simp only [lowerJet,hj,if_true]
        exact hp.1.neg
      simp only [lowerJet,hj,if_false]
      exact Spatial.fixed z 0
    have hb : SData z (datum G κ h m) (required J n) :=
      fun k l hkl => ha k l (hkl.trans (needed hn))
    apply (((hf hb hx).sub hx) n q (by unfold required; omega)).congr
    filter_upwards [unit_event hz] with u hy
    funext t
    exact ((hu h hh u hy).1 n hn q hq t).symm

theorem Built.spatial_sign (hu : Built G κ m B J F U)
    (hz : ‖z‖ < 1) (hh : h ∈ Ioc 0 1)
    (ha : SData z (datum G κ h m) (3*J)) (hf : MapsSpatial F)
    (hj : j < J) (hq : q ≤ retained J j) (σ : Bool) :
    Spatial z (fun u => asReal (project σ (U h u j q))) ∧
    ∀ v, Dx z v (fun u => asReal (project σ (U h u j q))) =
      asReal (project σ (fderiv ℝ (fun u => U h u j q) z v)) :=
  spatial_project (hu.spatial_list hz hh ha hf hj (q:=q) (by omega))
    (hu.spatial_list hz hh ha hf hj (q:=q+1) (by omega)) (hu.local_graph hz hh hj hq) σ

#print axioms unit_event
#print axioms Built.local_graph
#print axioms Built.spatial_list
#print axioms Built.spatial_sign
end Helmholtz.P1S5Flow
end
