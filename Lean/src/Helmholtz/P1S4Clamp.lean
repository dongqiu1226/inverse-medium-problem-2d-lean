import Helmholtz.P1S4Gain

/-! Lemma 4.4, C. Bounded physical separation in both actual
kernels, with the diameter uniform for all small h. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short Helmholtz.P1S4Profile Helmholtz.P1S4Rows
namespace Helmholtz.P1S4Actual

def Clamp (K : Term) :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t, K h x y t ≠ 0 → ‖x-y‖ ≤ D

variable {m : ℝ → Plane → ℝ} {b e : Symbol} {χ : ℝ → ℝ} {L : Plane → ℂ}

theorem clamp_of_compact {K : Term} {S T : Set Plane} (hs : IsCompact S)
    (ht : IsCompact T) (hk : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t, K h x y t ≠ 0 → x ∈ S ∧ y ∈ T) :
    Clamp K := by
  obtain ⟨A,hA⟩ := hs.isBounded.subset_ball 0
  obtain ⟨B,hB⟩ := ht.isBounded.subset_ball 0
  refine ⟨max 1 (A+B),by positivity,?_⟩
  filter_upwards [hk] with h hh x y t hp
  obtain ⟨hx,hy⟩ := hh x y t hp
  have h₁ := hA hx
  have h₂ := hB hy
  rw [mem_ball,dist_zero_right] at h₁ h₂
  exact ((norm_sub_le x y).trans (add_le_add h₁.le h₂.le)).trans (le_max_right _ _)

theorem Pure.fixed_zero (hb : Pure b) {h : ℝ} (hh : 0 < h) {x : Plane}
    (hx : x ∉ Prod.fst '' tsupport (Function.uncurry b)) : fixedRow b h x = 0 := by
  obtain ⟨_,_,ht⟩ := budget hb.smooth hb.compact
  rw [fixed_row ht hh]
  apply packet_zero ht hh
  intro ξ
  by_contra hξ
  exact hx ⟨(x,ξ),subset_tsupport _ hξ,rfl⟩

theorem paired_clamp (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (hb : Pure b) (he : Pure e) :
    Clamp (paired m b e χ id) := by
  refine clamp_of_compact (hb.compact.isCompact.image continuous_fst)
    (he.compact.isCompact.image continuous_fst) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh x y t hk
  constructor
  · by_contra hx
    exact hk (by simp [paired,hb.fixed_zero hh hx])
  by_contra hy
  exact hk (by simp [paired,he.fixed_zero hh hy])

theorem twist_clamp (hm : Smoothing m) (H : Profile χ) (hb : Pure b)
    (hl : HasCompactSupport L) : Clamp (twist id L (core m b χ)) := by
  refine clamp_of_compact (hb.compact.isCompact.image continuous_fst) hl.isCompact ?_
  filter_upwards [(core_freezing hm H hb).1] with h hh x y t hk
  constructor
  · by_contra hx
    exact hk (by rw [twist,hh.2.support hh.1 hx,zero_mul])
  exact subset_tsupport L (right_ne_zero_of_mul hk)

#print axioms clamp_of_compact
#print axioms Pure.fixed_zero
#print axioms paired_clamp
#print axioms twist_clamp
end Helmholtz.P1S4Actual
end
