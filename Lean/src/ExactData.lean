import PaperNorms
/- Free choice of a pair of physical representatives at each positive
frequency. No joint measurability of that choice is needed. -/
noncomputable section
namespace Helmholtz.Main.WindowAudit
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Diff.Regularization (Agrees differentiableMedia)
open Helmholtz.Simple.Diff.LowerAudit.Coefficients
open Helmholtz.Critical Helmholtz.Critical.WFC0
set_option maxHeartbeats 3600000

def observable {ε : ℝ} (q : Pair ε) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ G H : Forward,
    ForwardProblem {q.val.1} G ∧ ForwardProblem {q.val.2} H ∧
      f k = observedError G H q.val.1 q.val.2 k

def exactData (F : Forward) : Prop :=
  ∀ {ε : ℝ} (q : Pair ε),
    gap q = distance 2 q.val.1.n q.val.2.n ∧ observable q (err F q) ∧
    ∀ f : ℝ → ℝ, observable q f → ContinuousOn f (Ioi 0) ∧
      (∀ k : ℝ, 0 < k → f k = err F q k) ∧
      (∀ I : Set ℝ, I ⊆ Ioi 0 → f '' I = err F q '' I ∧
        maximum f I = maximum (err F q) I ∧ (genuine f I ↔ genuine (err F q) I)) ∧
      ∀ K : ℝ, 0 < K → Data.mean f K = Data.mean (err F q) K

theorem all_data {F : Forward} {H : Radial.Profile} (c : ClassicalFacts H)
    (phys : ForwardProblem differentiableMedia F)
    (unique : ∀ T ⊆ differentiableMedia, ∀ G : Forward, ForwardProblem T G → Agrees T F G) :
    exactData F := by
  intro ε q
  have hd : {n | small actual ε n} ⊆ differentiableMedia := by
    intro n hn
    have h : ContDiff ℝ ∞ n.n := hn.1
    exact contDiff_infty.mp h 1
  have hu : q.val.1 ∈ differentiableMedia := hd (show q.val.1 ∈ {n | small actual ε n} from q.property.1.1)
  have hv : q.val.2 ∈ differentiableMedia := hd (show q.val.2 ∈ {n | small actual ε n} from q.property.2.1)
  have hf : ForwardProblem {n | small actual ε n} F := fun n hn => phys n (hd hn)
  refine ⟨(distance_two q.val.1 q.val.2).symm,?_,?_⟩
  · intro k _
    exact ⟨F,F,fun n hn => phys n ((singleton_subset_iff.mpr hu) hn),
      fun n hn => phys n ((singleton_subset_iff.mpr hv) hn),rfl⟩
  intro f read
  have eq (k : ℝ) (hk : 0 < k) : f k = err F q k := by
    obtain ⟨G,J,g,t,h⟩ := read k hk
    have eg := unique {q.val.1} (singleton_subset_iff.mpr hu) G g _ (mem_singleton _) k hk
    have ej := unique {q.val.2} (singleton_subset_iff.mpr hv) J t _ (mem_singleton _) k hk
    rw [h,observedError,← eg,← ej]
    rfl
  refine ⟨(err_at_positive c hf q).congr (fun k hk => eq k hk),eq,?_,?_⟩
  · intro I hi
    have im : f '' I = err F q '' I := image_congr (fun k h => eq k (hi h))
    have mx : maximum f I = maximum (err F q) I := congrArg sSup im
    refine ⟨im,mx,?_⟩
    unfold genuine
    rw [im,mx]
  intro K hk
  unfold Data.mean
  apply congrArg (2/K * ·)
  exact setIntegral_congr_fun measurableSet_Icc (fun k h => eq k ((half_pos hk).trans_le h.1))

#print axioms all_data
end Helmholtz.Main.WindowAudit
end

