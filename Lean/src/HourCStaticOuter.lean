import HourCStaticInner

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


theorem outer_finish (loc : Locality) (hm : Smoothing m) (hl : Limit m σ a)
    (hR : 0 < R) (hb : 0 ≤ b) (hT : 0 ≤ T) (N : ℕ) :
    Along σ (fun E h => ∀ s ∈ Icc 0 T,
      (∀ z, disk R b T (order N) (order N) s z ≠ 0 → window R b T z = 1) →
      ‖exterior h R b T * action h (disk R b T (order N) (order N) s)‖ ≤ E*h^(N:ℝ)) := by
  obtain ⟨_,hw⟩ := window_limited hR hb hT
  let L := Letter.fixedDiff (window R b T) hw.smooth hw.pure.compact
  let A := outerFamily hR b T (order N) (order N)
  filter_upwards [loc.rapid hm hl [L,.diff A] N] with E hE
  filter_upwards [hE] with l hh s hs hwin
  have hA : A.Region 0 s := outer_region hR hs b _ _
  have hL : Product m (σ l) [L] (exterior (σ l) R b T) {z | window R b T z ≠ 1} :=
    .single ⟨rfl,rfl⟩
  have he : action (σ l) (disk R b T (order N) (order N) s) = 1-A.quant (σ l) 0 s :=
    (sub_sub_cancel (1:Op) _).symm
  rw [he]
  apply hh _ _ (hL.split (Family.complement_single hA))
  intro z hz
  apply hz.1
  apply hwin
  intro he
  exact hz.2 (show 1-disk R b T (order N) (order N) s z = (1:ℝ) by rw [he,sub_zero])

theorem outer_start (loc : Locality) (hm : Smoothing m) (hl : Limit m σ a)
    (hw : Cutoff w D) (H : Profile χ)
    (hr : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ tsupport (w h), level (m h) z ∈ tsupport χ → ‖z‖ ≤ R)
    (hR : 0 < R) (b : ℝ) (hT : 0 ≤ T) (N : ℕ) : Along σ (fun E h => ∀ i < order N,
      (∀ z : Pair, ‖z‖ ≤ R → outside R b T (order N) (i+1) 0 z = 0) →
      ‖observable h R b T (order N) (i+1) 0 * (filterOp m χ h * (D h)†)‖ ≤ E*small h N) := by
  apply Along.forall_lt (n:=order N) (P:=fun i E h =>
      (∀ z : Pair, ‖z‖ ≤ R → outside R b T (order N) (i+1) 0 z = 0) →
      ‖observable h R b T (order N) (i+1) 0 * (filterOp m χ h * (D h)†)‖ ≤ E*small h N)
  intro i hi
  exact outer_initial loc hm hl hw H hr (outerFamily hR b T (order N) (i+1)) 0
    (outer_region hR ⟨le_rfl,hT⟩ b (order N) (i+1)) N

theorem outer_estimates (ref : ClassicalRules) (hm : Smoothing m) (hl : Limit m σ a)
    (hw : Cutoff w D) (H : Profile χ) (p : Program χ)
    (hr : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ tsupport (w h), level (m h) z ∈ tsupport χ → ‖z‖ ≤ R)
    (hR : 0 < R) (hb : 0 ≤ b) (hT : 0 ≤ T) (N : ℕ) :
    Along σ (fun E h => ∀ t,
      Estimates (filterOp m χ h * (D h)†) (clockOp m p h)
        (clockField p (m h)) R b T t h E N) := by
  filter_upwards [rows ref hm hl p (outerFamily hR b T (order N)) N,
    outer_finish ref.locality hm hl hR hb hT N,
    outer_start ref.locality hm hl hw H hr hR b hT N] with E h₁ h₂ h₃
  filter_upwards [large_h hl,h₁,h₂,h₃] with l hh hr' hfin hinit t
  exact ⟨hinit,hfin,
    fun i hi s hs => (outer_step hR hh.1 hr' hi hs t).commute,
    fun i hi s hs => (outer_step hR hh.1 hr' hi hs t).upper,
    fun i hi s hs => (outer_step hR hh.1 hr' hi hs t).nest⟩

#print axioms outer_finish
#print axioms outer_start
#print axioms outer_estimates
end Helmholtz.StaticConstruction
end
