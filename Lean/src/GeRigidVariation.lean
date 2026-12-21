import GeRigidTangent

/-!
Lemma 5.3, lines 1568–1571. Classification C.
First variation of the actual disk infimum by differentiation in
the initial subarc parameter. There is no assumption that the
minimizer varies differentiably with respect to the two endpoints.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {b s t p : ℝ} {n : Index} {γ : Arc}

def tangential (b : ℝ) (γ : Arc) (s : ℝ) :=
  inner ℝ (arcTangent b s) (derivWithin γ seg 0)

theorem entry_variation (hb : 1 < b) (hn : CollarMedium b n)
    (h : Admissible b (boundaryPoint b s) (boundaryPoint b t) γ)
    (hs : constantSpeed n γ) (hm : time b n s t = length n γ)
    (ha : Away b n) (he : boundaryPoint b s ≠ boundaryPoint b t) :
    tangential b γ s + length n γ*entryRate (time b n) s t = 0 := by
  have h₀ : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  let f (d : ℝ) := inner ℝ (arcTangent b s) (γ d-boundaryPoint b s) +
    d*length n γ*entryRate (time b n) s t
  have hd := (h.1.differentiableOn one_ne_zero 0 h₀).hasDerivWithinAt
  have hi := (innerSL ℝ (arcTangent b s)).hasFDerivAt.comp_hasDerivWithinAt 0
    (hd.sub_const (boundaryPoint b s))
  have hj := (((hasDerivAt_id' (0:ℝ)).mul_const (length n γ)).mul_const
    (entryRate (time b n) s t)).hasDerivWithinAt (s := seg)
  have hv : HasDerivWithinAt f (tangential b γ s +
      length n γ*entryRate (time b n) s t) seg 0 := by
    rw [← one_mul (length n γ)]
    exact hi.add hj
  have hh : (fun _ : ℝ ↦ (0:ℝ)) =ᶠ[𝓝[seg] (0:ℝ)] f := by
    filter_upwards [self_mem_nhdsWithin,starts_near hb h] with d hd' hu
    symm
    unfold f
    rw [real_inner_comm]
    exact touching_derivative hb hn h hs hm ha he hd' hu
  have hz := hv.congr_of_eventuallyEq hh (by simp [f,h.2.1])
  exact (hz.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h₀)).symm.trans
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 h₀))

theorem incidence_of_entry (hb : 1 < b) (hn : CollarMedium b n)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) (circulation b))
    (h : Admissible b (boundaryPoint b s) (boundaryPoint b (s+u)) γ)
    (hs : constantSpeed n γ) (hm : time b n s (s+u) = length n γ)
    (ha : Away b n) (hp : tangential b γ s = length n γ*p) :
    incidence b n s u = p := by
  have he := arc_distinct (zero_lt_one.trans hb) hu s
  have hv := entry_variation hb hn h hs hm ha he
  rw [incidence_open n hu s]
  apply mul_left_cancel₀ (positive_length hb hn h he).ne'
  rw [mul_neg]
  linarith

#print axioms entry_variation
#print axioms incidence_of_entry
end Helmholtz.Simple.Rigidity
end
