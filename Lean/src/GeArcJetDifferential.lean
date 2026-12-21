import GeArcJetRatio

/-!
Lemma 5.6, lines 1785–1791. Classification C.
Check that the sample operations actually differentiate the entries.
No generic operator regularity assumption is needed.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

abbrev Trace := ℝ → Sample
def IsJet (F : Trace) (x : ℝ) :=
  HasDerivAt (fun y ↦ (F y).v) (F x).d x ∧
  HasDerivAt (fun y ↦ (F y).d) (F x).dd x ∧
  ContinuousAt (fun y ↦ (F y).dd) x

variable {F G : Trace} {x : ℝ}

theorem IsJet.v (h : IsJet F x) : ContinuousAt (fun y ↦ (F y).v) x := h.1.continuousAt
theorem IsJet.d (h : IsJet F x) : ContinuousAt (fun y ↦ (F y).d) x := h.2.1.continuousAt

theorem IsJet.prod (h : IsJet F x) (g : IsJet G x) :
    IsJet (fun y ↦ (F y).prod (G y)) x :=
  ⟨h.1.mul g.1,(h.2.1.mul g.1).add (h.1.mul g.2.1),
    ((h.2.2.mul g.v).add (h.d.mul g.d)).add ((h.d.mul g.d).add (h.v.mul g.2.2))⟩

theorem implicit_quotient {f g : Scalar} {f' g' : ℝ} (h : HasDerivAt f f' x)
    (k : HasDerivAt g g' x) (hz : g x ≠ 0) :
    HasDerivAt (fun t ↦ f t / g t) ((f' - (f x/g x)*g')/g x) x := by
  refine (h.div k hz).congr_deriv ?_
  field_simp
  <;> ring

theorem IsJet.ratio (h : IsJet F x) (g : IsJet G x) (hz : (G x).v ≠ 0) :
    IsJet (fun y ↦ (F y).ratio (G y)) x := by
  have h₁ := implicit_quotient h.1 g.1 hz
  have h₂ := implicit_quotient (h.2.1.sub (h₁.mul g.2.1)) g.1 hz
  have hv := h₁.continuousAt
  have hd := h₂.continuousAt
  refine ⟨h₁,?_,?_⟩
  · simp only [Sample.ratio]
    refine h₂.congr_deriv ?_
    simp only [Pi.sub_apply,Pi.mul_apply]
    ring
  · exact ((h.2.2.sub ((continuousAt_const.mul hd).mul g.d)).sub
      (hv.mul g.2.2)).div g.v hz

theorem IsJet.root (h : IsJet F x) (hz : 0 < (F x).v) :
    IsJet (fun y ↦ (F y).root) x := by
  have hv := h.1.sqrt hz.ne'
  have h₀ : 2*Real.sqrt (F x).v ≠ 0 := by positivity
  have hd := implicit_quotient h.2.1 (hv.const_mul 2) h₀
  refine ⟨hv,?_,?_⟩
  · simp only [Sample.root]
    refine hd.congr_deriv ?_
    ring
  · exact (h.2.2.sub ((continuousAt_const.mul hd.continuousAt).mul hd.continuousAt)).div
      (continuousAt_const.mul hv.continuousAt) h₀

def pull (A W : Trace) (T : Scalar) (x : ℝ) := sampled (A (T x)) (W (T x))

theorem IsJet.pull {T : Scalar} (h : IsJet F (T x)) (g : IsJet G (T x))
    (ht : HasDerivAt T (G (T x)).v x) :
    IsJet (pull F G T) x := by
  have hp := h.prod g
  have h₁ := hp.1.comp x ht
  have h₂ := (hp.2.1.mul g.1).comp x ht
  have hc := ((hp.2.2.mul g.v).add (hp.d.mul g.d)).mul g.v
  exact ⟨h₁,h₂,hc.comp ht.continuousAt⟩

#print axioms IsJet.v
#print axioms IsJet.d
#print axioms IsJet.prod
#print axioms implicit_quotient
#print axioms IsJet.ratio
#print axioms IsJet.root
#print axioms IsJet.pull
end Helmholtz.Simple.FiniteMorse.RealArc
end
