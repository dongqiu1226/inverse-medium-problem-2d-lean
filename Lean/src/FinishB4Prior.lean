import FinishB1Open
import HourDRegular
import Helmholtz.P1S5Closure
import SmoothApprox

/-! §5, main.tex 1439–1444. The smoothing class is made of actual media.
All constants on this class precede the choice of the measured band. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Prior
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1800000

def SmoothBound (U : Set Medium) (B : ℝ) :=
  ∀ n ∈ U, ContDiff ℝ ∞ n.n ∧
    ∀ j : ℕ, j ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ j n.n x‖ ≤ B

def Approx (S U : Set Medium) :=
  ∀ a ∈ S, ∃ u : ℕ → Medium, (∀ i, u i ∈ U) ∧
    Tendsto (fun i => (u i).l2) atTop (𝓝 a.l2) ∧
    Tendsto (fun i => (u i).linf) atTop (𝓝 a.linf) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ j : ℕ, j ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ j (u i).n x - iteratedFDeriv ℝ j a.n x‖ < η)

def Close (k : ℕ) (r : ℝ) (f g : Plane → ℝ) :=
  ∀ j : ℕ, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g x‖ < r

/-- The local C² openness of simplicity on a *fixed* disk. No
uniformity over metrics and no simultaneous collar is stipulated. -/
abbrev OpenDisks := Helmholtz.Simple.Upper.Incoming.Boundary.SimpleOpen

variable {j k l : ℕ} {r t β ε : ℝ} {f g h : Plane → ℝ} {n : Medium}

theorem Close.symm (a : Close k r f g) : Close k r g f := by
  intro i hi x
  rw [norm_sub_rev]
  exact a i hi x

theorem Close.trans (a : Close k r f g) (b : Close k t g h) : Close k (r+t) f h := by
  intro i hi x
  rw [← dist_eq_norm]
  apply lt_of_le_of_lt (dist_triangle _ (iteratedFDeriv ℝ i g x) _)
  rw [dist_eq_norm,dist_eq_norm]
  exact add_lt_add (a i hi x) (b i hi x)

theorem Close.mono (a : Close k r f g) (hj : j ≤ k) (hr : r ≤ t) : Close j t f g :=
  fun i hi x => (a i (hi.trans hj) x).trans_le hr

theorem Close.point (a : Close k r f g) (x : Plane) : ‖f x - g x‖ < r := by
  have b := a 0 (Nat.zero_le k) x
  rwa [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp,
    Function.comp_apply,Function.comp_apply,← dist_eq_norm,
    LinearIsometryEquiv.dist_map,dist_eq_norm] at b

theorem native (h : n ∈ regular l β ε) : ContDiff ℝ l n.n := by
  have he : n.n = (fun x => n.n x-1) + fun _ => (1:ℝ) := by
    funext x
    rw [Pi.add_apply,sub_add_cancel]
  rw [he]
  exact h.1.add contDiff_const

theorem contrast (h : ContDiff ℝ j f) (hj : j ≠ 0) :
    iteratedFDeriv ℝ j (fun x => f x - 1) = iteratedFDeriv ℝ j f := by
  change iteratedFDeriv ℝ j (f - fun _ => 1) = _
  rw [iteratedFDeriv_sub h contDiff_const,iteratedFDeriv_const_of_ne hj,sub_zero]

theorem top (h : n ∈ regular l β ε) (hl : l ≠ 0) (x y : Plane) :
    ‖iteratedFDeriv ℝ l n.n x - iteratedFDeriv ℝ l n.n y‖ ≤ ε * ‖x-y‖^β := by
  have hn := native h
  obtain ⟨_,B,D,_,ht,hb,hD⟩ := h
  have hz : 0 ≤ ∑ i ∈ Finset.range (l+1), B i := Finset.sum_nonneg fun i hi =>
    (norm_nonneg _).trans (hb _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x)
  rw [← contrast hn hl]
  exact (hD x y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem regular_class {S : Set Medium} (hb : 0 < β) (hv : β ≤ 1)
    (hm : 5 ≤ (l:ℝ)+β) (he : 0 < ε) (hS : S ⊆ regular l β ε) :
    ∃ (l : ℕ) (β M : ℝ), 0 < β ∧ β ≤ 1 ∧ 5 ≤ (l:ℝ)+β ∧ 0 < M ∧
      ∀ n ∈ S, ContDiff ℝ l n.n ∧
        (∀ j : ℕ, j ≤ l → ∀ x, ‖iteratedFDeriv ℝ j (fun y => n.n y - 1) x‖ ≤ M) ∧
        ∀ x y, ‖iteratedFDeriv ℝ l n.n x - iteratedFDeriv ℝ l n.n y‖ ≤ M * ‖x-y‖^β := by
  have hl : 4 ≤ l := by exact_mod_cast (by linarith : (4:ℝ) ≤ (l:ℝ))
  exact ⟨l,β,ε,hb,hv,hm,he,fun n hn =>
    ⟨native (hS hn),HourD.regular_jets (hS hn),top (hS hn) (by omega)⟩⟩

theorem realize_medium (hc : Continuous f) (hp : ∀ x, 0 < f x)
    (he : ∀ x, 1 ≤ ‖x‖ → f x = 1) : ∃ n : Medium, n.n = f := by
  have hs : HasCompactSupport (fun x => f x - 1) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 1)
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h =>
      hx (sub_eq_zero.mpr (he x h.le)))
  have hd : Continuous (fun x => f x - 1) := hc.sub continuous_const
  have h₂ : MemLp (fun x => f x - 1) 2 volume := hd.memLp_of_hasCompactSupport hs
  have hi : MemLp (fun x => f x - 1) ⊤ volume := hd.memLp_of_hasCompactSupport hs
  exact ⟨⟨f,hc,hp,he,h₂.toLp _,hi.toLp _,h₂.coeFn_toLp,hi.coeFn_toLp⟩,rfl⟩

end Helmholtz.Simple.Diff.Smoothing
end
