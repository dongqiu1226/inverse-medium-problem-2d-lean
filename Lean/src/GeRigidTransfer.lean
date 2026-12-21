import GeRigidLens

/-!
Lemma 5.3, lines 1568–1581. Classification C.
Primitive substitution in the actual tangential coordinate.
No density theorem for the incoming measure is assumed.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

def observe (w U : Traces) (s p : ℝ) := w s (s+U s p)

def averageIn (w U : Traces) (s : ℝ) :=
  ∫ p in (-1:ℝ)..1, observe w U s p

def lifted (b : ℝ) (n : Index) (U w : Traces) (s u : ℝ) :=
  integralTo (-1) 1 (observe w U s) (incidence b n s u)

variable {b u s : ℝ} {n m : Index} {U V w : Traces} {X Y : Family}

theorem Lens.trace_cont (h : Lens b n U X)
    (hw : Continuous (w s)) : ContinuousOn (observe w U s) phases :=
  hw.comp_continuousOn (continuousOn_const.add (h s).1)

theorem Lens.lifted_cont (h : Lens b n U X) (hb : 1 < b) (hn : CollarMedium b n)
    (ha : Away b n) (hw : Continuous (w s)) :
    ContinuousOn (lifted b n U w s) (Icc 0 (circulation b)) :=
  (integral_cont (h.trace_cont hw) (by norm_num)).comp_continuousOn
    (incidence_continuous hb hn ha s)

theorem Lens.lifted_deriv (h : Lens b n U X) (hb : 1 < b) (hn : CollarMedium b n)
    (ha : Away b n) (hw : Continuous (w s)) (hu : u ∈ Ioo (0:ℝ) (circulation b)) :
    HasDerivAt (lifted b n U w s)
      (w s (s+u)*deriv (incidence b n s) u) u := by
  have hi := h.exit hb hn ha s hu
  have hv := integral_diff (h.trace_cont hw) (by norm_num) (incidence b n s u)
  rw [extended_eq _ (Ioo_subset_Icc_self hi.1),observe,hi.2] at hv
  exact hv.comp u (incidence_diff (zero_lt_one.trans hb) ha hu s).hasDerivAt

theorem incidence_difference (hb : 1 < b) (ha : Away b n) (hc : Away b m)
    (s : ℝ) (hu : u ∈ Ioo (0:ℝ) (circulation b)) :
    incidence b n s u - incidence b m s u = -entryRate (difference b n m) s (s+u) := by
  rw [incidence_open n hu s,incidence_open m hu s,
    entry_difference ha hc (arc_distinct (zero_lt_one.trans hb) hu s)]
  ring

theorem lifted_start (b : ℝ) (n : Index) (U w : Traces) (s : ℝ) :
    lifted b n U w s 0 = averageIn w U s := by
  rw [lifted,incidence_zero,integral_end _ (by norm_num : (-1:ℝ) ≤ 1)]
  rfl

theorem lifted_end (hb : 0 < b) (n : Index) (U w : Traces) (s : ℝ) :
    lifted b n U w s (circulation b) = 0 := by
  rw [lifted,incidence_end hb,integral_start]

#print axioms Lens.trace_cont
#print axioms Lens.lifted_cont
#print axioms Lens.lifted_deriv
#print axioms incidence_difference
#print axioms lifted_start
#print axioms lifted_end
end Helmholtz.Simple.Rigidity
end
