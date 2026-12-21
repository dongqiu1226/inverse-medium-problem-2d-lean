import CoPartition

/- Lemma 4.5. A compact spatial cutoff is included in every piece,
also in the complement. The identity used for the complement holds
throughout a phase neighborhood, even in the transition of λ. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open scoped ContDiff

def window («λ₀» : Plane → ℝ) (a : Sym) : Sym := fun z => «λ₀» z.1 * a z

theorem window_support («λ₀» : Plane → ℝ) (a : Sym) :
    tsupport (window «λ₀» a) ⊆ tsupport a := by
  apply closure_mono
  intro z hz he
  exact hz (by simp [window,he])

theorem window_cone («λ₀» : Plane → ℝ) {a : Sym} (h : coneSupport a) :
    coneSupport (window «λ₀» a) :=
  fun x hx y hy => h x (window_support _ _ hx) y (window_support _ _ hy)

theorem window_gap {ι : Type*} {F : ι → ℝ → Phase → Phase} {τ T : ℝ}
    («λ₀» : Plane → ℝ) {a : Sym} (h : enlargedGap F τ T a) :
    enlargedGap F τ T (window «λ₀» a) := by
  obtain ⟨d,O,hd,ho,hsub,hg⟩ := h
  exact ⟨d,O,hd,ho,(window_support _ _).trans hsub,hg⟩

def complementAway (d D e E : ℝ) (b : Sym) : Prop :=
  ∀ n : Medium, (∀ x, d ≤ n x ∧ n x ≤ D) → ∀ z : Phase, energy n z ∈ Icc e E →
    z ∉ tsupport b

theorem complement_away {I : Finset Phase} {f : Phase → Sym} {«λ₀» : Plane → ℝ}
    {L d D e E : ℝ} (hd : 0 < d) (he : 0 < e)
    (hcutoff : tsupport «λ₀» ⊆ closedBall (0:Plane) L)
    (hs : phaseRegion L (Real.sqrt (e*d)) (Real.sqrt (E*D)) ⊆
      interior {z : Phase | ∑ i ∈ I, f i z = 1}) :
    complementAway d D e E (complementSymbol «λ₀» (∑ i ∈ I, window «λ₀» (f i))) := by
  intro n hn z hz
  change z ∉ closure (Function.support _)
  rw [mem_closure_iff_frequently]
  apply not_not.mpr
  by_cases hx : z.1 ∈ tsupport «λ₀»
  · have hl : ‖z.1‖ ≤ L := by simpa [mem_closedBall] using hcutoff hx
    have hu := hs (in_protected hd he (hn _).1 (hn _).2 hl hz)
    filter_upwards [mem_interior_iff_mem_nhds.mp hu] with y hy
    change (∑ i ∈ I, f i y) = 1 at hy
    simp [Function.mem_support,complementSymbol,Finset.sum_apply,window,
      ← Finset.mul_sum,hy]
  · have ho := (isClosed_tsupport «λ₀»).isOpen_compl.preimage
      (continuous_fst : Continuous (fun z : Phase => z.1))
    filter_upwards [ho.mem_nhds hx] with y hy
    have h0 : «λ₀» y.1 = 0 := by
      by_contra hh
      exact hy (subset_closure (show y.1 ∈ Function.support «λ₀» from hh))
    simp [Function.mem_support,complementSymbol,Finset.sum_apply,window,h0]

theorem patch_family {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {F : ι → ℝ → Phase → Phase} {τ T d D e E L : ℝ} {«λ₀» : Plane → ℝ}
    (partition : smoothCover) (hd : 0 < d) (he : 0 < e) (hτ : 0 < τ)
    (hc : ContDiff ℝ ∞ «λ₀») (hcutoff : tsupport «λ₀» ⊆ closedBall (0:Plane) L)
    (hF : Continuous (fun v : ι × ℝ × Phase => F v.1 v.2.1 v.2.2))
    (hz : ∀ i z, F i 0 z = z) (ha : ∀ i z s t, F i (s+t) z = F i s (F i t z))
    (hesc : ∀ i z, 0 < ‖z.2‖ → escapesFuture (F i) z) :
    ∃ (I : Finset Phase) (f : Phase → Sym),
      (∀ i ∈ I, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧
        tsupport (f i) ⊆ phaseRegion (L+1) (Real.sqrt (e*d)/2) (Real.sqrt (E*D)+1) ∧
        coneSupport (f i) ∧ enlargedGap F τ T (f i)) ∧
      complementAway d D e E (complementSymbol «λ₀» (∑ i ∈ I, f i)) := by
  let u := Real.sqrt (e*d)
  let v := Real.sqrt (E*D)
  have hu : 0 < u := by dsimp [u]; positivity
  let K := phaseRegion (L+1) (u/2) (v+1)
  have hb : phaseRegion L u v ⊆ interior K :=
    region_buffer (by linarith) (by linarith) (by linarith)
  have hmin : ∀ z ∈ K, u/2 ≤ ‖z.2‖ := fun z h => h.2.1
  obtain ⟨c,r,hc',hr,I,hcov,hg⟩ := common_patches
    (region_compact (L+1) (u/2) (v+1)) (half_pos hu) hmin hτ hF.continuousOn
    (fun i z _ => hz i z) (fun i z _ => ha i z)
    (fun i z h => hesc i z ((half_pos hu).trans_le (hmin z h)))
  obtain ⟨f,hf,hs⟩ := subordinate partition (region_compact _ _ _) hb hc' hr hcov hg
  refine ⟨I,fun i => window «λ₀» (f i),?_,complement_away hd he hcutoff hs⟩
  intro i hi
  obtain ⟨h1,h2,hK,h3,h4⟩ := hf i hi
  exact ⟨(hc.comp contDiff_fst).mul h1,
    (show IsCompact (tsupport (f i)) from h2).of_isClosed_subset
      (isClosed_tsupport _) (window_support _ _),
    (window_support _ _).trans hK,window_cone _ h3,window_gap _ h4⟩

#print axioms window_support
#print axioms window_cone
#print axioms window_gap
#print axioms complement_away
#print axioms patch_family
end Helmholtz.Paper.SmoothRows
end
