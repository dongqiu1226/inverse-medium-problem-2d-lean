import FinishB3Slab

/-! Mixed derivative estimates and Schwarz commutation for the actual
boundary distance, on the slightly larger disk used in Lemma 5.6. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.Stationary (Controlled Optics Distinct PairX)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo.Ge (basis_norm)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Adaptive Incoming.Boundary
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3200000

variable {n j : ℕ} {C D R A : ℝ} {x v : Plane} {t : ℝ} {F : Optics}
  {S : Set Medium} {hs : SimpleFamily S} {s : Survey}

theorem SlabCost.component (h : SlabCost F 0 D C) (hx : x ∈ InDisk D) (hv : ‖v‖ ≤ 1) :
    Controlled 4 C (fun t => fderiv ℝ (slab F 0 t) x v) := by
  have h₁ (t : ℝ) : AtCost 5 C (full F 0) (x,t) := h (x,t) ⟨hx,mem_univ _⟩
  have he : (fun t => fderiv ℝ (slab F 0 t) x v) =
      alongTime (direct (v,0) (full F 0)) x := funext fun t => h.space hx (by decide) t v
  rw [he]
  exact controlled_section (fun t => (h₁ t).direct (by simp [Prod.norm_def,hv]))

theorem SlabCost.swap (h : SlabCost F 0 D C) (hx : x ∈ InDisk D) (v : Plane)
    (hj : j ≤ 4) :
    iteratedDeriv j (fun t => fderiv ℝ (slab F 0 t) x v) =
      fun t => fderiv ℝ (slab F j t) x v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    exact funext fun t => (h.derivative hx (by omega) t v).deriv

theorem SlabCost.mixed (h : SlabCost F 0 D C) : Mixed F D C ∧ InitialJets F D C := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,fun x hx i => h.component hx (basis_norm i).le⟩
  · intro x hx
    have he : F.travel x = alongTime (full F 0) x := by
      funext t
      simp [alongTime,full,slab]
    rw [he]
    exact controlled_section (fun t => h (x,t) ⟨hx,mem_univ _⟩)
  · intro j hj t x hx
    exact space_one ((h.all (j:=j) (by omega) (x,t) ⟨hx,mem_univ _⟩).drop (by omega))
  · intro j hj t x hx
    exact space_two ((h.all (j:=j) (by omega) (x,t) ⟨hx,mem_univ _⟩).drop (by omega))
  · intro q hq
    exact (h.component hq.1 (secant_norm hq).le).down
  intro q hq j hj t
  exact congrFun (h.swap hq.1 (unitSecant q) (by omega : j ≤ 4)) t

theorem physical_time (hd : D < s.b) (hR : s.b < R)
    {m : Medium} (h : SmoothDisk m R) (p : Site) (hp : p ∈ cylinder D) :
    full (s.model m) 0 p = optical s.b m p := by
  rw [full,slab,iteratedDeriv_zero]
  exact h.minimum (s.hd.trans s.hb).le hR (ball_subset_closedBall
    (ball_subset_ball hd.le hp.1)) (on_boundary (s.hd.trans s.hb) p.2)

theorem Geometry.mixed (h : Geometry hs R) (hd : D < s.b) (hR : s.b < R)
    (hf : SmoothBound S A) :
    ∃ H : ℝ, 0 < H ∧ ∀ m ∈ S, Mixed (s.model m) D H ∧ InitialJets (s.model m) D H := by
  obtain ⟨ht,_⟩ := h.site (n:=3) (zero_lt_one.trans (s.hd.trans s.hb)) hd hR
    (fifth hf) le_rfl zero_le_one
  obtain ⟨C,hC,hb⟩ := ht.all_bounds
  refine ⟨C+1,by positivity,?_⟩
  intro m hm
  apply SlabCost.mixed
  intro p hp
  let i : S := ⟨m,hm⟩
  have h₁ : AtCost 5 (C+1) (optical s.b m) p :=
    ⟨ht.regular i p hp,fun j hj => (hb i p hp j hj).trans (by linarith)⟩
  apply h₁.congr
  filter_upwards [(cylinder_open D).mem_nhds hp] with q hq
  exact physical_time hd hR (h.disk i) q hq

#print axioms Geometry.mixed
end Helmholtz.Simple.Upper.Uniform
end
