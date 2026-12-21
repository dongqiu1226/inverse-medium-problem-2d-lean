import GeArcJetPair

/-!
Lemma 5.6, lines 1785–1791 and 1827–1829. Classification C.
The derivative bound for both transformed amplitudes is computed
from the same divided differences used for the inverse speed.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R α β M d x y : ℝ} {w : Scalar} {J : Prop} {F G A B : Trace} {C : Sample}

theorem Whole.v_cont (hf : Whole R F) :
    ContinuousOn (fun t ↦ (F t).v) (zone R) :=
  fun t ht ↦ (hf t ht).v.continuousWithinAt

theorem Whole.d_cont (hf : Whole R F) :
    ContinuousOn (fun t ↦ (F t).d) (zone R) :=
  fun t ht ↦ (hf t ht).d.continuousWithinAt

theorem Whole.dd_cont (hf : Whole R F) :
    ContinuousOn (fun t ↦ (F t).dd) (zone R) :=
  fun t ht ↦ (hf t ht).2.2.continuousWithinAt

theorem matched_average (hw : normalized w) (hf : Whole R F) (hg : Whole R G)
    (hx : x ∈ zone R) (hy : y ∈ zone R)
    (hc : ∀ t ∈ unitSeg, Match J C d (F (t*x)) (G (t*y))) :
    Match J C d (averaged w F x) (averaged w G y) := by
  have hv := norm_dominated hw
  exact ⟨avg_pair hw hv hf.v_cont hg.v_cont hx hy (fun t ht ↦ (hc t ht).1),
    avg_pair hw hv.succ hf.d_cont hg.d_cont hx hy (fun t ht ↦ (hc t ht).2.1),
    fun hj ↦ avg_pair hw hv.succ.succ hf.dd_cont hg.dd_cont hx hy
      (fun t ht ↦ (hc t ht).2.2 hj)⟩

theorem Morse.lower (p : Morse R α β) (hw : normalized w)
    (he : (fun t ↦ (F t).v) = p.h) (hx : x ∈ zone R) :
    α ≤ (averaged w F x).v := by
  simp only [averaged,he]
  exact (avg_range hw p.continuous p.pinched hx).1

theorem matched_speed (p q : Morse R α β) (ha : 0 < α) (hd : 0 ≤ d)
    (hx : x ∈ zone R) (hy : y ∈ zone R)
    (hf : Whole R F) (hg : Whole R G)
    (hp : (fun t ↦ (F t).v) = p.h) (hq : (fun t ↦ (G t).v) = q.h)
    (hc : ∀ t ∈ unitSeg, Match J C d (F (t*x)) (G (t*y))) :
    Match J (jacCost C C α) d (speed F x) (speed G y) :=
  (matched_average norm_triangular hf hg hx hy hc).jacSample
    (matched_average norm_linear hf hg hx hy hc) ha
    (p.lower norm_triangular hp hx) (q.lower norm_triangular hq hy)
    (p.lower norm_linear hp hx) (q.lower norm_linear hq hy) hd

def amplitudeCost (α M : ℝ) :=
  (sampleCost (Sample.uniform M) (jacCost (Sample.uniform M) (Sample.uniform M) α)).size

theorem matched_pull (p q : Morse R α β) (ha : 0 < α) (hd : 0 ≤ d)
    (hx : x ∈ win R α) (hy : y ∈ win R α)
    (hf : Whole R F) (hg : Whole R G)
    (hp : (fun t ↦ (F t).v) = p.h) (hq : (fun t ↦ (G t).v) = q.h)
    (hc : ∀ t ∈ unitSeg, Match J (Sample.uniform M) d
      (F (t*p.inv x)) (G (t*q.inv y)))
    (hA : Match J (Sample.uniform M) d (A (p.inv x)) (B (q.inv y))) :
    Match J (Sample.uniform (amplitudeCost α M)) d
      (pull A (speed F) p.inv x) (pull B (speed G) q.inv y) :=
  (hA.sampled (matched_speed p q ha hd (p.at_inv ha hx).1 (q.at_inv ha hy).1
    hf hg hp hq hc)).size hd

#print axioms Whole.v_cont
#print axioms Whole.d_cont
#print axioms Whole.dd_cont
#print axioms matched_average
#print axioms Morse.lower
#print axioms matched_speed
#print axioms matched_pull
end Helmholtz.Simple.FiniteMorse.RealArc
end
