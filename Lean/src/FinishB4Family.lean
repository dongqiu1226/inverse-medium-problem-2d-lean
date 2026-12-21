import FinishB4Neighborhood
import P1S5Close

/-! §5, main.tex 1442–1444. Choose the whole smooth family before the
frequency, the instrument and the two media. The second construction
also works at every smaller witness radius with the same smooth family
and with no change to the original Hölder budget. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Prior
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz.Concentration.P1S5Geometry (small_mono)
open Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2600000

variable {S : Set Medium} {l : ℕ} {β ε : ℝ}

theorem increase {e : ℝ} (h : e ≤ ε) : regular l β e ⊆ regular l β ε := by
  intro n hn
  obtain ⟨hd,B,D,hD,hb,h₁,h₂⟩ := hn
  exact ⟨hd,B,D,hD,hb.trans h,h₁,h₂⟩

theorem smooth_family_exact (op : OpenDisks) (hs : SimpleFamily S)
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε) (hm : 5 ≤ (l:ℝ)+β)
    (hS : S ⊆ regular l β ε) :
    ∃ U : Set Medium, ∃ B : ℝ, 1 ≤ B ∧ SimpleFamily U ∧ U ⊆ regular l β ε ∧
      SmoothBound U B ∧ Approx S U := by
  obtain ⟨d,hd,hop⟩ := neighborhood op hs
  let U := {m : Medium | ContDiff ℝ ∞ m.n ∧ m ∈ regular l β ε ∧
    ∃ n ∈ S, Close 2 d m.n n.n}
  have hr : U ⊆ regular l β ε := fun _ h => h.2.1
  have hh : SimpleFamily U :=
    ⟨regular_class hb hv hm (by linarith : 0 < ε+1)
      (hr.trans (increase (by linarith))),hop U (fun _ h => h.2.2)⟩
  obtain ⟨B,hB,hu⟩ := smooth_bound hh (fun _ h => h.1)
  refine ⟨U,B,hB,hh,hr,hu,dense ?_⟩
  have hl : 4 ≤ l := by exact_mod_cast (by linarith : (4:ℝ) ≤ (l:ℝ))
  obtain ⟨M,hM,hp⟩ := uniform_fourth hs
  intro n hn t ht
  obtain ⟨r,w,hw,m,hq,hf,hc⟩ := exists_scale hl (zero_le_one.trans hM)
    (hS hn) (hp n hn).2.2 (lt_min hd ht)
  exact ⟨m,⟨hf,hw.regular (hS hn) hv hq,n,hn,hc.mono (by decide) (min_le_left _ _)⟩,
    hc.mono le_rfl (min_le_right _ _)⟩

theorem smooth_family (op : OpenDisks) (hs : SimpleFamily S) (hb : 0 < β)
    (hv : β ≤ 1) (he : 0 ≤ ε) (hm : 5 ≤ (l:ℝ)+β) (hS : S ⊆ regular l β ε) :
    ∃ U : Set Medium, ∃ B : ℝ, 0 < B ∧ SimpleFamily U ∧ U ⊆ regular l β B ∧
      SmoothBound U B ∧ Approx S U := by
  obtain ⟨U,M,hM,hu,hr,hd,ha⟩ := smooth_family_exact op hs hb hv he hm hS
  exact ⟨U,max M ε,(zero_lt_one.trans_le hM).trans_le (le_max_left _ _),hu,
    hr.trans (increase (le_max_right _ _)),hd.mono (le_max_left _ _),ha⟩

def smoothSmall (l : ℕ) (β ε : ℝ) :=
  {n : Medium | n ∈ smallClass l β ε ∧ ContDiff ℝ ∞ n.n}

theorem smooth_small (hs : SimpleFamily (smallClass l β ε))
    (_hb : 0 < β) (hv : β ≤ 1) (_he : 0 < ε) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ U : Set Medium, ∃ B : ℝ, 0 < B ∧ SimpleFamily U ∧ U ⊆ smallClass l β ε ∧
      SmoothBound U B ∧
      ∀ e : ℝ, 0 < e → e ≤ ε → Approx (smallClass l β e) (U ∩ smallClass l β e) := by
  let U := smoothSmall l β ε
  have hu : U ⊆ smallClass l β ε := fun _ h => h.1
  have hh := simple_subset hs hu
  obtain ⟨B,hB,hd⟩ := smooth_bound hh (fun _ h => h.2)
  refine ⟨U,B,zero_lt_one.trans_le hB,hh,hu,hd,?_⟩
  have hl : 4 ≤ l := by exact_mod_cast (by linarith : (4:ℝ) ≤ (l:ℝ))
  obtain ⟨M,hM,hp⟩ := uniform_fourth hs
  intro e _ he
  apply dense
  intro n hn t ht
  obtain ⟨r,w,hw,m,hq,hf,hc⟩ := exists_scale hl (zero_le_one.trans hM)
    (small_regular hn) (hp n (small_mono hn he)).2.2 ht
  have hm' := hw.small hn hv hq
  exact ⟨m,⟨⟨small_mono hm' he,hf⟩,hm'⟩,hc⟩

#print axioms smooth_family_exact
#print axioms smooth_family
#print axioms smooth_small
end Helmholtz.Simple.Diff.Smoothing
end
