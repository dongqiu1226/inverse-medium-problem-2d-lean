import FinishASingle

/-! §4.2, the two physical products use the same finite seminorm
budget and the same constants. No compactness in h or uniform
symbol estimates at all derivative orders at once are required. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed

set_option maxHeartbeats 2400000

theorem ScalarTaylor.products (t : ScalarTaylor) : SpectralProducts := by
  intro m hm f hf K hk a b ha hb ha' hb' u v L N
  obtain ⟨j,F,hj⟩ := t.exterior f hf L N
  obtain ⟨c,C,B,hc,hC,hB,hu⟩ := metric_at hm j
  obtain ⟨R,hr⟩ := ha'
  obtain ⟨T,ht⟩ := hb'
  let J := 2*(L+2)+N
  obtain ⟨A,hA,fa⟩ := chart_jets hk ha hr (max j J)
  obtain ⟨E,hE,fb⟩ := chart_jets hk hb ht (max j J)
  let M := max (max A E) (max B C)
  have h₁ : A ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : E ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hs := hA.trans h₁
  have hp := zero_lt_one.trans_le hs
  obtain ⟨D,hD,hd⟩ := hj c C M u v hc hC hp
  refine ⟨D*M^F,by positivity,?_⟩
  filter_upwards [eventually_range,hu] with h r e y hy
  have qa := (hr y hy).smooth
  have qb := (ht y hy).smooth
  have ga := (fa y hy).lower (le_max_left j J) h₁
  have gb := (fb y hy).lower (le_max_left j J) h₂
  have htay := hd h r m (e.raise h₃) (a y) (b y)
    qa (hr y hy).pure.compact qb (ht y hy).pure.compact (ga.scale qa r) (gb.scale qb r)
  have control : Bounds m (a y) (b y) h M J := by
    refine ⟨hs,?_,qa,qb,(fa y hy).lower (le_max_right j J) h₁,
      (fb y hy).lower (le_max_right j J) h₂⟩
    intro x
    rw [Real.norm_of_nonneg (hc.le.trans (e.values x).1)]
    exact (e.values x).2.trans h₄
  have left := (htay .before).series r control hD.le
  have right := (htay .after).series r control hD.le
  rw [left_terms (plus_constant qa u) (plus_constant qb v)] at left
  rw [right_terms (plus_constant qa u) (plus_constant qb v)] at right
  exact ⟨left,right⟩

theorem staticFacts {Q : Quantizer} (op : Left Q) (z : Composition Q)
    (f : Functional Q) (t : ScalarTaylor) (cv : Calderon) (sh : Sharp) : StaticFacts :=
  ⟨⟨Q,algebra z op f⟩,t.products,cv,sh⟩

#print axioms ScalarTaylor.products
#print axioms staticFacts
end Helmholtz.StaticConstruction.Standard.Fixed
end
