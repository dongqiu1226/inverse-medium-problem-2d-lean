import FinishB3Paths
import FinishB4Prior

/-! §5. The smoothed family is a subfamily of its compact closure.
The compact parameter is used for first-order inverse charts and
positivity. Higher-jet estimates are taken only on the original set. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior (Param media covers uniform_positive)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Set Filter Metric
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1024

variable {S : Set Medium} {n : ℕ} {β ε : ℝ}

def index (hs : SimpleFamily S) (a : S) := (covers hs a.property).choose
theorem in_family (hs : SimpleFamily S) (a : S) : media hs (index hs a) = a.val :=
  (covers hs a.property).choose_spec

def MetricJets (S : Set Medium) (n : ℕ) (β : ℝ) :=
  Jets n β univ (fun i : S => i.val.n)

theorem fifth (h : SmoothBound S ε) : MetricJets S 5 0 := by
  refine ⟨fun i x _ => (contDiff_infty.mp (h i i.property).1 5).contDiffAt,?_⟩
  intro j hj
  exact Size.step_zero ⟨|ε|,abs_nonneg _,fun i x _ =>
    ((h i i.property).2 j hj x).trans (le_abs_self _)⟩

theorem prior (h : S ⊆ Diff.regular n β ε) (hb : 0 ≤ β) (hu : β ≤ 1) :
    MetricJets S n β := by
  let f := fun i : S => fun x => i.val.n x - 1
  have h₀ : Jets n β univ f := by
    refine from_convex convex_univ hb hu (fun i x _ => (h i.property).1.contDiffAt) ?_ ?_
    · intro j hj
      refine ⟨|ε|,abs_nonneg _,?_⟩
      intro i x _
      obtain ⟨_,B,D,hD,hB,u,_⟩ := h i.property
      have hv : B j ≤ ∑ k ∈ Finset.range (n+1), B k := by
        refine Finset.single_le_sum (f:=B) ?_ (Finset.mem_range.mpr (by omega))
        intro k hk
        exact (norm_nonneg _).trans (u k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) 0)
      exact (u j hj x).trans (by linarith [le_abs_self ε])
    refine ⟨|ε|,abs_nonneg _,?_⟩
    intro i x _ y _
    obtain ⟨_,B,D,hD,hB,u,v⟩ := h i.property
    have hv : 0 ≤ ∑ k ∈ Finset.range (n+1), B k :=
      Finset.sum_nonneg fun k hk => (norm_nonneg _).trans
        (u k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) 0)
    exact (v x y).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self ε])
      (Real.rpow_nonneg (norm_nonneg _) _))
  exact (h₀.add isOpen_univ (Jets.constant _ 1)).congr fun _ _ _ =>
    Eventually.of_forall fun _ => (sub_add_cancel _ _).symm

theorem raw_field {p : PhaseJet} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ jetField p := by
  have hx : ContDiffAt ℝ ∞ (fun z : PhaseJet => z.1) p := contDiffAt_fst
  have hd : ContDiffAt ℝ ∞ (fun z : PhaseJet => z.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hv : ContDiffAt ℝ ∞ (fun z : PhaseJet => z.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
  have hg := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.contDiffAt.comp p hd
  have h₁ := ((hd.clm_apply hv).div hx hp.ne').smul hv
  have h₂ := ((hv.norm_sq ℝ).div ((contDiffAt_const (c:=(2:ℝ))).mul hx)
    (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp.ne')).smul hg
  exact hv.prodMk (h₁.sub h₂).neg

theorem MetricJets.field (h : MetricJets S (n+1) β)
    (hs : SimpleFamily S) (hne : S.Nonempty) (hb : 0 ≤ β) (hu : β ≤ 1) (R : ℝ) :
    Jets n β (ball 0 R) (fun i : S => geodesicField i.val) := by
  unfold MetricJets at h
  let X := ContinuousLinearMap.fst ℝ Plane Plane
  let V := ContinuousLinearMap.snd ℝ Plane Plane
  have h₁ := h.down.compose isOpen_ball hb (Jets.dilation R X hb hu)
    (linear_modulus _ _) (fun _ _ _ => mem_univ _)
  have h₂ := h.derivative.compose isOpen_ball hb (Jets.dilation R X hb hu)
    (linear_modulus _ _) (fun _ _ _ => mem_univ _)
  have h₃ : Jets n β (ball 0 R) (fun i : S => loadJet i.val) :=
    h₁.prod isOpen_ball (h₂.prod isOpen_ball (Jets.dilation R V hb hu))
  obtain ⟨c,hc,_,hm⟩ := uniform_positive hs hne
  apply h₃.separated (g:=jetField) isOpen_ball (isClosed_le (continuous_const (y:=c))
    (continuous_fst : Continuous (fun p : PhaseJet => p.1)))
  · intro i x _
    change c ≤ i.val.n x.1
    simpa only [in_family] using hm (index hs i) x.1
  intro p hp
  exact raw_field (hc.trans_le hp)

theorem MetricJets.field_reg (h : MetricJets S (n+1) β) (i : S) :
    ContDiff ℝ n (geodesicField i.val) := by
  have hn : ContDiff ℝ (↑(n+1:ℕ)) i.val.n := contDiff_iff_contDiffAt.mpr
    fun x => h.1 i x (mem_univ _)
  have hl : ContDiff ℝ n (loadJet i.val) :=
    ((hn.of_le (show (n:ℕ∞ω) ≤ ↑(n+1:ℕ) by simp)).comp contDiff_fst).prodMk
      (((hn.fderiv_right (m:=n) (by simp)).comp contDiff_fst).prodMk contDiff_snd)
  exact contDiff_iff_contDiffAt.mpr fun p =>
    (contDiffAt_infty.mp (raw_field (p:=loadJet i.val p) (i.val.pos p.1)) n).comp p hl.contDiffAt

end Helmholtz.Simple.Upper.Uniform
end
