import HourCStaticRows

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


variable {x y : Pair} {f g : Pair → ℝ}

theorem inner_finish (loc : Locality) (hm : Smoothing m) (hl : Limit m σ a)
    (hd : 0 < d) (hf : ContDiff ℝ ∞ f) (hs : ∀ z : Pair, f z ≠ 0 → ‖z-x‖ ≤ d^2)
    (v : ℝ) (N : ℕ) : Along σ (fun E h => ∀ t,
      let F := tube x (Hamilton a) t d v (order N) (order N) (duration t d)
      (∀ z, ‖z-x‖ ≤ d^2 → F z = 1) →
        ‖action h f-action h f*action h F‖ ≤ E*h^(N:ℝ)) := by
  let L := Letter.compact f hf (box_compact hs)
  let A := innerFamily x (Hamilton a x) hd v (order N) (order N)
  filter_upwards [loc.rapid hm hl [L,.diff A] N] with E hE
  filter_upwards [hE] with l hh t F hF
  have hA : A.Region (node (Hamilton a) x t d) (duration t d) :=
    inner_region x (Hamilton a) hd ⟨(duration_bound hd t).1,le_rfl⟩ v _ _
  have hL : Product m (σ l) [L] (action (σ l) f) (Function.support f) := .single ⟨rfl,rfl⟩
  have he : action (σ l) f-action (σ l) f*action (σ l) F =
      action (σ l) f*(1-action (σ l) F) := by rw [mul_sub,mul_one]
  rw [he]
  apply hh _ _ (hL.split (Family.complement_single hA))
  exact fun z hz => hz.2 (hF z (hs z hz.1))

theorem inner_start (loc : Locality) (hm : Smoothing m) (hl : Limit m σ a)
    (hd : 0 < d) (hg : ContDiff ℝ ∞ g) (hs : ∀ z : Pair, g z ≠ 0 → ‖z-y‖ ≤ d^2)
    (x : Pair) (v : ℝ) (N : ℕ) : Along σ (fun E h => ∀ i < order N, ∀ t,
      let F := tube x (Hamilton a) t d v (order N) (i+1) 0
      (∀ z, ‖z-y‖ ≤ d^2 → F z = 0) →
        ‖action h F*action h g‖ ≤ E*small h N) := by
  let L := Letter.compact g hg (box_compact hs)
  let A := innerFamily x (Hamilton a x) hd v (order N)
  have h (i : ℕ) := loc.tiny hm hl [.family (A (i+1)),L] N
  have k := Along.forall_lt (n:=order N) (P:=fun i E h =>
    ∀ X S, Product m h [.family (A (i+1)),L] X S → (∀ z, z ∉ S) →
      ‖X‖ ≤ E*small h N) (fun i _ => h i)
  filter_upwards [k] with E hE
  filter_upwards [hE] with l hh i hi t F hF
  have hA : (A (i+1)).Region (node (Hamilton a) x t d) 0 :=
    inner_region x (Hamilton a) hd ⟨le_rfl,(duration_bound hd t).1⟩ v _ _
  have hL : Product m (σ l) [L] (action (σ l) g) (Function.support g) := .single ⟨rfl,rfl⟩
  apply hh i hi _ _ ((Family.single hA).split hL)
  exact fun z hz => hz.1 (hF z (hs z hz.2))

set_option maxHeartbeats 1200000 in
theorem inner_estimates (ref : ClassicalRules) (hm : Smoothing m) (hl : Limit m σ a)
    {C : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ K) (hC : ‖Hamilton a x‖+12 ≤ C)
    (hb : ∀ᶠ l in atTop, Band K (m (σ l)) U ε d C)
    (hp : ∀ (a : Plane → ℝ) (z : Pair), 0 < a z.1 → level a z ∈ U →
      clockField p a z = Hamilton a z)
    (hf : ContDiff ℝ ∞ f) (hs : ∀ z : Pair, f z ≠ 0 → ‖z-x‖ ≤ d^2)
    (hg : ContDiff ℝ ∞ g) (hk : ∀ z : Pair, g z ≠ 0 → ‖z-y‖ ≤ d^2)
    (N : ℕ) : Along σ (fun E h => ∀ t,
      Products (action h f) (action h g) (clockOp m p h) x y (Hamilton (m h))
        (tube x (Hamilton a) t d v (order N)) t d h E N) := by
  obtain ⟨c,_,hc,_,ha⟩ := hm.1
  filter_upwards [rows ref hm hl p (innerFamily x (Hamilton a x) hd v (order N)) N,
    inner_finish ref.locality hm hl hd hf hs v N,inner_start ref.locality hm hl hd hg hk x v N]
    with E h₁ h₂ h₃
  filter_upwards [large_h hl,hl.1.eventually ha,hb,h₁,h₂,h₃] with l hh ha' hb' hr hfin hinit t
  exact ⟨hfin t,fun i hi => hinit i hi t,
    fun i hi s hs => (inner_step (t:=t) hl hd hu hv hx hC hh.1
      (fun z => hc.trans_le (ha'.2 z).1) hb' hp hr hi hs).commute,
    fun i hi s hs => (inner_step (t:=t) hl hd hu hv hx hC hh.1
      (fun z => hc.trans_le (ha'.2 z).1) hb' hp hr hi hs).upper,
    fun i hi s hs => (inner_step (t:=t) hl hd hu hv hx hC hh.1
      (fun z => hc.trans_le (ha'.2 z).1) hb' hp hr hi hs).nest⟩

#print axioms inner_finish
#print axioms inner_start
#print axioms inner_estimates
end Helmholtz.StaticConstruction
end
