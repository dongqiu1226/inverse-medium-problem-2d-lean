import GeRigidVariation

/-!
Lemma 5.3, lines 1568–1578. Classification B-interface and C.
The exit lift U is forward arclength measured from the entry endpoint.
The unit tangential component is p. The scaled ray parameter is in
[0,1]. No change-of-variables formula involving travel times is an
input. Endpoints p = ±1 are only used for the continuous exit lift.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

abbrev Family := ℝ → ℝ → Arc
abbrev momentum := Ioo (-1:ℝ) 1
abbrev phases := Icc (-1:ℝ) 1

def Lens (b : ℝ) (n : Index) (U : Traces) (X : Family) : Prop :=
  ∀ s : ℝ, ContinuousOn (U s) phases ∧ SurjOn (U s) momentum (Ioo 0 (circulation b)) ∧
    ∀ p ∈ momentum,
      let u := U s p
      let γ := X s p
      u ∈ Ioo (0:ℝ) (circulation b) ∧
      Admissible b (boundaryPoint b s) (boundaryPoint b (s+u)) γ ∧
      constantSpeed n γ ∧ time b n s (s+u) = length n γ ∧
      tangential b γ s = length n γ*p

variable {n : Index} {U : Traces} {X : Family} {b p s u : ℝ}

theorem Lens.entry (h : Lens b n U X) (hb : 1 < b) (hn : CollarMedium b n)
    (ha : Away b n) (s : ℝ) (hp : p ∈ momentum) :
    incidence b n s (U s p) = p := by
  obtain ⟨hu,hγ,hs,hm,ht⟩ := (h s).2.2 p hp
  exact incidence_of_entry hb hn hu hγ hs hm ha ht

theorem Lens.exit (h : Lens b n U X) (hb : 1 < b) (hn : CollarMedium b n)
    (ha : Away b n) (s : ℝ) (hu : u ∈ Ioo (0:ℝ) (circulation b)) :
    incidence b n s u ∈ momentum ∧ U s (incidence b n s u) = u := by
  obtain ⟨p,hp,he⟩ := (h s).2.1 hu
  rw [← he,h.entry hb hn ha s hp]
  exact ⟨hp,rfl⟩

theorem Lens.one_to_one (h : Lens b n U X) (hb : 1 < b) (hn : CollarMedium b n)
    (ha : Away b n) (s : ℝ) : InjOn (U s) momentum := by
  intro p hp q hq he
  exact (h.entry hb hn ha s hp).symm.trans
    ((congrArg (incidence b n s) he).trans (h.entry hb hn ha s hq))

theorem Lens.reverse_order (h : Lens b n U X) (hb : 1 < b) (hn : CollarMedium b n)
    (ha : Away b n) (s : ℝ) : StrictAntiOn (incidence b n s) (Icc 0 (circulation b)) := by
  intro u hu v hv huv
  have hc := incidence_continuous hb hn ha s
  have hp := zero_lt_one.trans hb
  have ht : v ∈ Ioo (0:ℝ) (circulation b) ∨ v = circulation b :=
    or_iff_not_imp_right.mpr fun he ↦ ⟨hu.1.trans_lt huv,lt_of_le_of_ne hv.2 he⟩
  have hm : u ∈ Ioo (0:ℝ) (circulation b) ∨ u = 0 :=
    or_iff_not_imp_right.mpr fun he ↦ ⟨lt_of_le_of_ne hu.1 (Ne.symm he),huv.trans_le hv.2⟩
  rcases hm with h₀|rfl
  · have ha₀ := h.exit hb hn ha s h₀
    rcases ht with h₁|rfl
    · have ha₁ := h.exit hb hn ha s h₁
      by_contra! he
      have hg : incidence b n s v ∈ Icc (incidence b n s u) (incidence b n s 0) :=
        ⟨he,by rw [incidence_zero]; exact ha₁.1.2.le⟩
      obtain ⟨w,hw,hq⟩ := intermediate_value_Icc' hu.1
        (hc.mono (Icc_subset_Icc le_rfl hu.2)) hg
      have hw₀ : 0 < w := by
        rcases hw.1.eq_or_lt with hh|hh
        · rw [← hh,incidence_zero] at hq
          exact (ha₁.1.2.ne hq.symm).elim
        exact hh
      have hw₁ := h.exit hb hn ha s (u := w) ⟨hw₀,hw.2.trans_lt h₀.2⟩
      have hw₂ : w = v := hw₁.2.symm.trans ((congrArg (U s) hq).trans ha₁.2)
      exact huv.not_ge (hw₂ ▸ hw.2)
    · rw [incidence_end hp]
      exact ha₀.1.1
  · rw [incidence_zero]
    rcases ht with h₁|rfl
    · exact (h.exit hb hn ha s h₁).1.2
    · rw [incidence_end hp]
      norm_num

#print axioms Lens.entry
#print axioms Lens.exit
#print axioms Lens.one_to_one
#print axioms Lens.reverse_order
end Helmholtz.Simple.Rigidity
end
