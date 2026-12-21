import GeArcWeak

/-!
Lemma 5.6, lines 1792–1793. Classification C.
The complex amplitude is multiplied by the same inverse Jacobian
as the real one. One derivative suffices here.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R α β b M x : ℝ} {F : Trace} {B B' : ZAmp}

def speedCost (α M : ℝ) :=
  (jacCost (Sample.uniform M) (Sample.uniform M) α).size

def Morse.pullB (p : Morse R α β) (B : ZAmp) (x : ℝ) :=
  (p.jac x:ℂ)*B (p.inv x)

def Morse.pullB' (p : Morse R α β) (F : Trace) (B B' : ZAmp) (x : ℝ) :=
  let t := p.inv x
  ((((speed F t).d*p.jac x:ℝ):ℂ)*B t) + (p.jac x:ℂ)*((p.jac x:ℂ)*B' t)

def Corrector (R M : ℝ) (B B' : ZAmp) :=
  (∀ t ∈ zone R, HasDerivAt B (B' t) t) ∧ ContinuousOn B' (zone R) ∧
    ∀ t ∈ zone R, ‖B t‖ ≤ M ∧ ‖B' t‖ ≤ M

theorem Morse.corrector (p : Morse R α β) (ha : 0 < α) (hb : b < R*Real.sqrt α)
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h)
    (hc : Corrector R M B B') :
    FirstC (p.pullB B) (p.pullB' F B B') b := by
  have hh := p.speed_jet ha hf hp
  have hj : (fun x ↦ (speed F (p.inv x)).v) = p.jac := funext (p.speed_eval hp)
  constructor
  · intro x hx
    have hw := window_inside hb hx
    have ht := (p.at_inv ha hw).1
    have hv := p.inv_diff ha hw
    have h₁ : HasDerivAt p.jac ((speed F (p.inv x)).d*p.jac x) x := by
      simpa only [Function.comp_def,hj] using (hh _ ht).1.comp x hv
    have h₂ := (hc.1 _ ht).hasFDerivAt.comp_hasDerivAt x hv
    have h₃ := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h₁).mul h₂
    simpa only [Morse.pullB,Morse.pullB',Function.comp_def,Complex.ofRealCLM_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.toSpanSingleton_apply,Complex.real_smul,Pi.mul_def] using! h₃
  intro x hx
  have hw := window_inside hb hx
  have ht := (p.at_inv ha hw).1
  have hv := p.inv_cont ha hw
  have ht' := p.jac_cont ha hw
  have hB := (hc.1 _ ht).continuousAt.comp hv
  have hB' := (hc.2.1.continuousAt (isOpen_Ioo.mem_nhds ht)).comp hv
  have h₁ := ((hh _ ht).d.comp hv).mul ht'
  have h₂ := Complex.continuous_ofReal.continuousAt.comp ht'
  exact (((Complex.continuous_ofReal.continuousAt.comp h₁).mul hB).add
    (h₂.mul (h₂.mul hB'))).continuousWithinAt

theorem Morse.jacSize (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α)
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h) (hc : TraceBound R M F) :
    |p.jac x| ≤ speedCost α M ∧ |(speed F (p.inv x)).d| ≤ speedCost α M := by
  have ht := (p.at_inv ha hx).1
  have hv := matched_speed p p ha le_rfl ht ht hf hf hp hp
    (fun t ht' ↦ hc.diagonal (inside ht ht'))
  rw [← p.speed_eval hp]
  exact ⟨(hv.size le_rfl).1.1,(hv.size le_rfl).2.1.1⟩

#print axioms Morse.corrector
#print axioms Morse.jacSize
end Helmholtz.Simple.FiniteMorse.RealArc
end
