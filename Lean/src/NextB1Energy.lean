import NextB1FirstVariation

/-! Identify the derivative of the true squared endpoint distance.
The squared distance is smooth at coincident endpoints; no singular
quotient by the length of a constant ray is introduced. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution components metric_speed accelerationTerm)
open Helmholtz.P1S5Polar (Joint)
open Flow Variation
open scoped Topology Real ContDiff
set_option maxHeartbeats 2600000

structure SmoothDisk (n : Medium) (b : ℝ) : Prop where
  simple : SimpleDisc n b
  launch : ∀ p ∈ openPairs b, ContDiffAt ℝ 3 (Function.uncurry (velocity n)) p
  path : ∀ q : Joint × ℝ, q.1 ∈ openPairs b →
    ContDiffAt ℝ 3 (fun w : Joint × ℝ => Boundary.path n w.1.1 w.1.2 w.2) q

def energy (n : Medium) (x y : Plane) := n.n x * ‖velocity n x y‖^2

variable {S : Set Medium} {b : ℝ} {n : Medium} {x y v : Plane}

theorem smooth_disk (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (hd : SimpleDisc (media hs a) b) : SmoothDisk (media hs a) b :=
  ⟨hd,fun _ hp => velocity_three hs hne a hd hp,fun _ hp => path_three_at hs hne a hd hp⟩

theorem distance_sq (n : Medium) (x y : Plane) : distance n x y ^ 2 = energy n x y := by
  rw [distance,initialSpeed,mul_pow,Real.sq_sqrt (n.pos _).le]
  rfl

theorem same_point (h : ValidPair n b x x) : distance n x x = 0 := by
  have hc : solution n x 0 (fun _ => (x,0)) := by
    refine ⟨rfl,?_⟩
    intro t
    simpa [accelerationTerm] using! (hasDerivAt_const t (x,(0:Plane)))
  rw [distance,initialSpeed,velocity,h.eq hc rfl,norm_zero,mul_zero]

theorem SmoothDisk.energy_smooth (h : SmoothDisk n b) (hx : x ∈ ball (0:Plane) b)
    (hy : y ∈ ball (0:Plane) b) : ContDiffAt ℝ 3 (energy n x) y :=
  contDiffAt_const.mul (((h.launch (x,y) ⟨hx,hy⟩).comp y
    (contDiffAt_const.prodMk contDiffAt_id)).norm_sq ℝ)

theorem SmoothDisk.energy_deriv (h : SmoothDisk n b) (hx : x ∈ ball (0:Plane) b)
    (hy : y ∈ ball (0:Plane) b) (v : Plane) :
    fderiv ℝ (energy n x) y v = 2*n.n y*inner ℝ (link n x y 1).2 v := by
  let Y := fun s : ℝ => y + s • v
  have hY : HasDerivAt Y v 0 := by
    simpa only [Y,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
  have h₀ : Y 0 = y := by simp [Y]
  have hY' : ∀ᶠ s : ℝ in 𝓝 0, Y s ∈ ball (0:Plane) b :=
    hY.continuousAt.eventually (isOpen_ball.mem_nhds (h₀.symm ▸ hy))
  have hh : ValidPair n b x y := valid (p:=(x,y)) h.simple ⟨hx,hy⟩
  have hf : ∀ᶠ s : ℝ in 𝓝 0, ValidPair n b x (Y s) :=
    hY'.mono (fun s hs => valid (p:=(x,Y s)) h.simple ⟨hx,hs⟩)
  let X : Sheet := fun p => Boundary.path n x (Y p.1) p.2
  let V : Sheet := fun p => (link n x (Y p.1) p.2).2
  let E := fun s => energy n x (Y s)
  have hc (t : ℝ) : ContDiffAt ℝ 2 X (0,t) := by
    let W := fun p : ℝ × ℝ => ((x,Y p.1),p.2)
    have hw : ContDiff ℝ 3 W := by unfold W Y; fun_prop
    have hm : (W (0,t)).1 ∈ openPairs b := ⟨hx,hY'.self_of_nhds⟩
    exact ((h.path (W (0,t)) hm).comp (0,t) hw.contDiffAt).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hv (t : ℝ) : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun u => X (s,u)) (V (s,t)) t :=
    hf.mono fun _ hp => (components hp.sol t).1
  have hn := h.simple.2.1.differentiable (by norm_num)
  have he (t : ℝ) : ∀ᶠ s : ℝ in 𝓝 0, n.n (X (s,t)) * ‖V (s,t)‖^2 = E s :=
    hf.mono fun _ hp => metric_speed hn hp.sol t
  have hd : HasDerivAt E (fderiv ℝ (energy n x) y v) 0 :=
    ((h.energy_smooth hx hy).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hY h₀.symm
  have hu := endpoint_formula hn hc hv
    (fun t => (components hf.self_of_nhds.sol t).2) he hd
  have ha : field X 0 = 0 :=
    (lateral (hc 0)).unique ((hasDerivAt_const (0:ℝ) x).congr_of_eventuallyEq
      (hf.mono fun _ hs => hs.start))
  have hb : field X 1 = v :=
    (lateral (hc 1)).unique (hY.congr_of_eventuallyEq (hf.mono fun _ hs => hs.stop))
  rw [hu,pair,pair,ha,hb,inner_zero_right,mul_zero,sub_zero]
  change 2*n.n (Boundary.path n x (Y 0) 1)*inner ℝ (link n x (Y 0) 1).2 v = _
  rw [h₀,hh.stop]

theorem SmoothDisk.distance_cont (h : SmoothDisk n b) (hx : x ∈ ball (0:Plane) b)
    (hy : y ∈ ball (0:Plane) b) : ContinuousAt (distance n x) y :=
  continuousAt_const.mul (((h.launch (x,y) ⟨hx,hy⟩).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).norm)

#print axioms SmoothDisk.energy_deriv
end Helmholtz.Simple.Upper.Incoming.Boundary
end
