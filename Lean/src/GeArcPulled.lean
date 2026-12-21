import GeArcJetCompare

/-!
Lemma 5.6, lines 1787–1791. Classification C.
Turn the transformed trace into an actual compact interval amplitude.
The support conditions are imposed on the original local cutoff.
At the center only the value matters.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R α β b x : ℝ} {F A : Trace}

def Vanish (A : Trace) (t : ℝ) := (A t).v = 0 ∧ (A t).d = 0

theorem pull_zero {W : Trace} {T : Scalar} (hA : Vanish A (T x)) :
    Vanish (pull A W T) x := by
  simp [pull,Vanish,sampled,Sample.weight,Sample.prod,hA.1,hA.2]

def from_trace (U : Trace) (h : ∀ x ∈ sym b, IsJet U x)
    (he : Vanish U (-b)) (he' : Vanish U b) : Amp b where
  f := fun x ↦ (U x).v
  g := fun x ↦ (U x).d
  h := fun x ↦ (U x).dd
  reg := ⟨⟨fun x hx ↦ (h x hx).1,fun x hx ↦ (h x hx).d.continuousWithinAt⟩,
    fun x hx ↦ (h x hx).2.1,fun x hx ↦ (h x hx).2.2.continuousWithinAt⟩
  lo := he
  hi := he'

def Morse.amplitude (p : Morse R α β) (ha : 0 < α) (hb : b < R*Real.sqrt α)
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h) (hA : Whole R A)
    (he : Vanish A (p.inv (-b))) (he' : Vanish A (p.inv b)) : Amp b :=
  from_trace (pull A (speed F) p.inv)
    (fun _ hx ↦ p.pull_jet ha hf hp hA (window_inside hb hx))
    (pull_zero he) (pull_zero he')

theorem Morse.amplitude_value (p : Morse R α β) (ha : 0 < α) (hb : b < R*Real.sqrt α)
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h) (hA : Whole R A)
    (he : Vanish A (p.inv (-b))) (he' : Vanish A (p.inv b)) (x : ℝ) :
    (p.amplitude ha hb hf hp hA he he').f x = p.jac x * (A (p.inv x)).v := by
  change (A (p.inv x)).v * (speed F (p.inv x)).v = _
  rw [p.speed_eval hp,mul_comm]

theorem Morse.amplitude_center (p : Morse R α β) (hR : 0 < R) (ha : 0 < α)
    (hb : b < R*Real.sqrt α)
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h) (hA : Whole R A)
    (he : Vanish A (p.inv (-b))) (he' : Vanish A (p.inv b)) :
    (p.amplitude ha hb hf hp hA he he').f 0 = (A 0).v / Real.sqrt (p.h 0) := by
  rw [p.amplitude_value,p.origin hR ha,p.jac_center hR ha]
  ring

#print axioms pull_zero
#print axioms Morse.amplitude_value
#print axioms Morse.amplitude_center
end Helmholtz.Simple.FiniteMorse.RealArc
end
