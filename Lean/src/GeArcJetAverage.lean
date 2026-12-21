import GeArcJetDifferential

/-!
Lemma 5.6, lines 1780–1791. Classification C.
Differentiate the two divided differences under the actual integral.
The inverse speed is recovered from these weighted jets.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def averaged (w : Scalar) (H : Trace) (x : ℝ) : Sample :=
  ⟨avg w (fun t ↦ (H t).v) x,
    avg (fun t ↦ w t*t) (fun t ↦ (H t).d) x,
    avg (fun t ↦ w t*t*t) (fun t ↦ (H t).dd) x⟩

def speed (H : Trace) (x : ℝ) : Sample :=
  jacSample (averaged triangular H x) (averaged (fun _ ↦ 1) H x)

def Whole (R : ℝ) (F : Trace) := ∀ x ∈ zone R, IsJet F x

variable {R α β b x : ℝ} {H A : Trace} {w : Scalar}

theorem Whole.averaged (hh : Whole R H) (hw : Continuous w) :
    Whole R (averaged w H) := by
  have hc : ContinuousOn (fun y ↦ (H y).v) (zone R) :=
    fun x hx ↦ (hh x hx).v.continuousWithinAt
  have hd : ContinuousOn (fun y ↦ (H y).d) (zone R) :=
    fun x hx ↦ (hh x hx).d.continuousWithinAt
  have he : ContinuousOn (fun y ↦ (H y).dd) (zone R) :=
    fun x hx ↦ (hh x hx).2.2.continuousWithinAt
  intro x hx
  exact ⟨avg_diff hw hc hd (fun y hy ↦ (hh y hy).1) hx,
    avg_diff (hw.mul continuous_id) hd he (fun y hy ↦ (hh y hy).2.1) hx,
    (avg_cont ((hw.mul continuous_id).mul continuous_id) he).continuousAt
      (isOpen_Ioo.mem_nhds hx)⟩

theorem Morse.speed_jet (p : Morse R α β) (ha : 0 < α) (hh : Whole R H)
    (he : (fun x ↦ (H x).v) = p.h) : Whole R (speed H) := by
  intro x hx
  refine ((hh.averaged norm_triangular.1 x hx).root ?_).ratio
    (hh.averaged norm_linear.1 x hx) ?_
  · simp only [averaged,he]
    exact ha.trans_le (avg_range norm_triangular p.continuous p.pinched hx).1
  · simp only [averaged,he]
    exact (ha.trans_le (avg_range norm_linear p.continuous p.pinched hx).1).ne'

theorem Morse.speed_eval (p : Morse R α β) (he : (fun x ↦ (H x).v) = p.h)
    (x : ℝ) : (speed H (p.inv x)).v = p.jac x := by
  simp only [speed,jacSample,averaged,Sample.root,Sample.ratio,he,Morse.jac,Q,mean]

theorem Morse.pull_jet (p : Morse R α β) (ha : 0 < α) (hh : Whole R H)
    (he : (fun x ↦ (H x).v) = p.h) (hA : Whole R A) (hx : x ∈ win R α) :
    IsJet (pull A (speed H) p.inv) x := by
  have ht := (p.at_inv ha hx).1
  refine (hA _ ht).pull (p.speed_jet ha hh he _ ht) ?_
  rw [p.speed_eval he]
  exact p.inv_diff ha hx

#print axioms Whole.averaged
#print axioms Morse.speed_jet
#print axioms Morse.speed_eval
#print axioms Morse.pull_jet
end Helmholtz.Simple.FiniteMorse.RealArc
end
