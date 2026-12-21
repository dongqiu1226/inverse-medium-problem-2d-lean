import FinishB3Point

/-! Arclength differentiation on the joint cylinder. The angular
coordinate is never reduced modulo a period during differentiation. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.Stationary (Controlled Optics Distinct PairX)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo.Ge (basis_norm)
open Set Filter Metric Adaptive
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 1024

variable {n j : ℕ} {C D : ℝ} {f : Site → ℝ} {x : Plane} {t : ℝ} {F : Optics}

def full (F : Optics) (j : ℕ) (p : Site) := slab F j p.2 p.1

theorem full_step (h : DifferentiableAt ℝ (full F j) (x,t)) :
    full F (j+1) (x,t) = direct (0,1) (full F j) (x,t) := by
  rw [full,slab,iteratedDeriv_succ]
  exact (time_diff h).deriv

def SlabCost (F : Optics) (j : ℕ) (D C : ℝ) :=
  ∀ p ∈ cylinder D, AtCost (5-j) C (full F j) p

theorem next_cost (h : SlabCost F j D C) (hj : j < 5) :
    SlabCost F (j+1) D C := by
  have he : 5-j = (5-(j+1))+1 := by omega
  rw [SlabCost,he] at h
  intro p hp
  apply ((h p hp).direct (v:=(0,1)) (by simp [Prod.norm_def])).congr
  filter_upwards [(cylinder_open D).mem_nhds hp] with q hq
  exact full_step (h q hq).diff

theorem SlabCost.all (h : SlabCost F 0 D C) (hj : j ≤ 5) :
    SlabCost F j D C := by
  induction j with
  | zero => exact h
  | succ j ih => exact next_cost (ih (by omega)) hj

abbrev planeIn := ContinuousLinearMap.inl ℝ Plane ℝ

theorem partial_space (h : DifferentiableAt ℝ f (x,t)) :
    HasFDerivAt (fun y => f (y,t)) ((fderiv ℝ f (x,t)).comp planeIn) x :=
  h.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x t)

theorem space_one (h : AtCost 1 C f (x,t)) :
    DifferentiableAt ℝ (fun y => f (y,t)) x ∧ ‖fderiv ℝ (fun y => f (y,t)) x‖ ≤ C := by
  refine ⟨(partial_space h.diff).differentiableAt,?_⟩
  rw [(partial_space h.diff).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Plane ℝ)).trans
      h.derivative.value)

theorem space_two (h : AtCost 2 C f (x,t)) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => f (y,t))) x ∧
    ‖fderiv ℝ (fderiv ℝ (fun y => f (y,t))) x‖ ≤ C := by
  let L := (ContinuousLinearMap.compL ℝ Plane Site ℝ).flip planeIn
  have hl : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro A
    rw [one_mul]
    exact (A.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Plane ℝ))
  have dg := h.derivative
  have hd := L.hasFDerivAt.comp x
    (dg.diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x t))
  have he : fderiv ℝ (fun y => f (y,t)) =ᶠ[𝓝 x]
      fun y => L (fderiv ℝ f (y,t)) := by
    have hc : ContinuousAt (fun y => (y,t)) x := by fun_prop
    filter_upwards [hc.eventually (h.smooth.eventually (by simp))] with y hy
    exact (partial_space (hy.differentiableAt (by norm_num))).fderiv
  refine ⟨(hd.congr_of_eventuallyEq he).differentiableAt,?_⟩
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hl).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_inl_le_one ℝ Plane ℝ)).trans dg.derivative.value)))

theorem SlabCost.space (h : SlabCost F 0 D C) (hx : x ∈ InDisk D)
    (hj : j ≤ 4) (t : ℝ) (v : Plane) :
    fderiv ℝ (slab F j t) x v = direct (v,0) (full F j) (x,t) := by
  have hd := (h.all (j:=j) (by omega)) (x,t) ⟨hx,mem_univ _⟩
  exact congrArg (fun A : Plane →L[ℝ] ℝ => A v)
    (partial_space (hd.drop (j:=1) (by omega)).diff).fderiv

theorem SlabCost.derivative (h : SlabCost F 0 D C) (hx : x ∈ InDisk D)
    (hj : j ≤ 3) (t : ℝ) (v : Plane) :
    HasDerivAt (fun u => fderiv ℝ (slab F j u) x v)
      (fderiv ℝ (slab F (j+1) t) x v) t := by
  have hd (p : Site) (hp : p ∈ cylinder D) : AtCost 2 C (full F j) p :=
    (h.all (j:=j) (by omega) p hp).drop (by omega)
  have hp : (x,t) ∈ cylinder D := ⟨hx,mem_univ _⟩
  have h₁ := hd (x,t) hp
  have hv : DifferentiableAt ℝ (direct (v,0) (full F j)) (x,t) :=
    h₁.derivative.diff.clm_apply (differentiableAt_const ((v,0) : Site))
  have he : full F (j+1) =ᶠ[𝓝 (x,t)] direct (0,1) (full F j) := by
    filter_upwards [(cylinder_open D).mem_nhds hp] with q hq
    exact full_step (hd q hq).diff
  have hm := time_diff hv
  rw [direct_commute (by simpa using h₁.smooth)] at hm
  rw [h.space hx (j:=j+1) (by omega),direct,he.fderiv_eq]
  exact hm.congr_of_eventuallyEq (Eventually.of_forall fun u => h.space hx (by omega) u v)

end Helmholtz.Simple.Upper.Uniform
end
