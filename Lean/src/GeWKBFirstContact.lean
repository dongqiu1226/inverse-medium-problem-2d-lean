import GeWKBStraight

/-!
Lemma 5.2, lines 1504–1506. Classification C.
Compactness gives a first contact with the unit disk if one exists.
The straight exterior segment then contradicts the source clearance.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

variable {n : ScalarField} {X : ChartMap} {s t θ : ℝ} {y : Plane}

theorem first_contact (h : GeodesicSegment n X s θ)
    (h₀ : 1 < ‖X 0 θ‖) (hs : 0 ≤ s) (h₁ : ‖X s θ‖ ≤ 1) :
    ∃ t ∈ Ioc (0:ℝ) s, ‖X t θ‖ ≤ 1 ∧ ∀ u ∈ Ioo (0:ℝ) t, 1 < ‖X u θ‖ := by
  let S := Icc (0:ℝ) s
  let f := fun t : S ↦ ‖X t θ‖
  have hc : Continuous f :=
    continuousOn_iff_continuous_restrict.mp h.position_cont.norm
  have hd : IsCompact {t : S | f t ≤ 1} :=
    (isClosed_le hc continuous_const).isCompact
  have he : {t : S | f t ≤ 1}.Nonempty := ⟨⟨s,hs,le_rfl⟩,h₁⟩
  obtain ⟨u,hu,hm⟩ := hd.exists_isMinOn he
    (continuous_subtype_val.continuousOn : ContinuousOn (fun t : S ↦ (t:ℝ)) _)
  have hit : ‖X (u:ℝ) θ‖ ≤ 1 := hu
  have hp : 0 < (u:ℝ) := lt_of_le_of_ne u.property.1 (by
    intro heq
    rw [← heq] at hit
    exact h₀.not_ge hit)
  refine ⟨u,⟨hp,u.property.2⟩,hit,?_⟩
  intro t ht
  by_contra! hh
  let v : S := ⟨t,ht.1.le,ht.2.le.trans u.property.2⟩
  have hv : v ∈ {t : S | f t ≤ 1} := hh
  exact ht.2.not_ge (hm hv)

def Launch (n : ScalarField) (X : ChartMap) (y : Plane) (s θ : ℝ) :=
  GeodesicSegment n X s θ ∧ X 0 θ = y ∧ momentumField n X 0 θ = direction θ

theorem Launch.flat (h : Launch n X y s θ) (hn : FlatOutside n)
    (hs : 0 ≤ s) (hr : 1+s < ‖y‖) :
    X s θ = flatCone y s θ ∧ 1 < ‖X s θ‖ := by
  have h₀ : 1 < ‖X 0 θ‖ := by rw [h.2.1]; linarith
  have hh (u : ℝ) (hu : u ∈ Icc (0:ℝ) s) : 1 < ‖X u θ‖ := by
    by_contra! hv
    have ht : GeodesicSegment n X u θ :=
      ⟨h.1.1,fun v hx ↦ h.1.2 v (Icc_subset_Icc le_rfl hu.2 hx)⟩
    obtain ⟨t,ht',he,hf⟩ := first_contact ht h₀ hu.1 hv
    have hx := h.1.exterior hn ⟨ht'.1.le,ht'.2.trans hu.2⟩ hf
    rw [h.2.1,h.2.2] at hx
    have hw : y = X t θ - t • direction θ := by rw [hx]; abel
    have hq := norm_sub_le (X t θ) (t • direction θ)
    rw [← hw,norm_smul,direction_unit,mul_one,Real.norm_eq_abs,abs_of_pos ht'.1] at hq
    linarith only [hq,he,ht'.2,hu.2,hr]
  have he := h.1.exterior hn ⟨hs,le_rfl⟩ (fun u hu ↦ hh u (Ioo_subset_Icc_self hu))
  rw [h.2.1,h.2.2] at he
  exact ⟨he,hh _ ⟨hs,le_rfl⟩⟩

#print axioms first_contact
#print axioms Launch.flat
end Helmholtz.Paper.WKB
end
