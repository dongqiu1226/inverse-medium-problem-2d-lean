import P1S5Affine59

/-!
The change of variables from angular endpoints to ordered arc-length
endpoints in Lemma 5.9 is an exact equality of outer measures.
A measurable exceptional set can also be selected inside the standard
half-open chart without modifying the constants.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Set MeasureTheory Metric Helmholtz.P1S5Flow
open Helmholtz.Data (arcPair energyError uniformError)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Concentration.BTwo.Ge (AffineDisk)
open scoped ENNReal

def arcSquare (B : ℝ) : Set Pair := Ico 0 (2*Real.pi*B) ×ˢ Ico 0 (2*Real.pi*B)

theorem arc_area_exact {B : ℝ} (hb : 0 < B) (U : Set Pair) :
    boundaryMeasure B ((B⁻¹ • ·) ⁻¹' U) = ENNReal.ofReal (B^2) * arcPair U := by
  have hw : MeasurableSet (arcSquare B) := measurableSet_Ico.prod measurableSet_Ico
  have hc : MeasurableSet canonicalSet := measurableSet_Ico.prod measurableSet_Ico
  have h (s : ℝ) : B⁻¹*s ∈ Helmholtz.Data.angles ↔ s ∈ Ico 0 (2*Real.pi*B) := by
    rw [← div_eq_inv_mul]
    change (0 ≤ s/B ∧ s/B < 2*Real.pi) ↔ (0 ≤ s ∧ s < 2*Real.pi*B)
    rw [le_div_iff₀ hb,zero_mul,div_lt_iff₀ hb]
  have he : ((B⁻¹ • ·) ⁻¹' U) ∩ arcSquare B = ((B⁻¹ • ·) ⁻¹' (U ∩ canonicalSet)) := by
    ext q
    change (B⁻¹ • q ∈ U ∧ q.1 ∈ Ico 0 (2*Real.pi*B) ∧ q.2 ∈ Ico 0 (2*Real.pi*B)) ↔
      (B⁻¹ • q ∈ U ∧ B⁻¹*q.1 ∈ Helmholtz.Data.angles ∧ B⁻¹*q.2 ∈ Helmholtz.Data.angles)
    rw [h,h]
  change volume.restrict (arcSquare B) _ = _ * volume.restrict canonicalSet U
  rw [Measure.restrict_apply' hw,Measure.restrict_apply' hc,he,
    Measure.addHaar_preimage_smul _ (inv_ne_zero hb.ne')]
  simp [Pair,Module.finrank_prod,inv_pow,abs_of_nonneg (sq_nonneg B)]

theorem lemma_5_9_measurable (ha : AffineDisk) {B e β : ℝ} {l : ℕ}
    (hb : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hv : β ≤ 1) (he : 0 < e) :
    let m := (l:ℝ)+β
    ∀ M : ℝ, 0 < M → ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧
      ∀ h ∈ Ioo 0 h₀, ∃ u ∈ smallClass l β e, ∃ v ∈ smallClass l β e,
        max (twoSize u) (twoSize v) ≤ C*h^(m-2) ∧
        c*h^m ≤ uniformError u v ∧ c*h^(m+1/2) ≤ energyError u v ∧
        ∃ E ⊆ arcSquare B, MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (C*h^2) ∧
          ∀ q ∈ arcSquare B, q ∉ E → |arcDistance B u q - arcDistance B v q| ≤ C*h^M := by
  dsimp only
  intro M hM
  obtain ⟨c,C,h₀,hc,hC,hh₀,H⟩ := lemma_5_9_affine ha hb hm hβ hv he M hM
  refine ⟨c,C,h₀,hc,hC,hh₀,?_⟩
  intro h hh
  obtain ⟨p,hp,ht,hz,hx,U,hU,hg⟩ := H h hh.1 hh.2
  have hw : MeasurableSet (arcSquare B) := measurableSet_Ico.prod measurableSet_Ico
  let V := toMeasurable (boundaryMeasure B) U
  refine ⟨p.1,hp.1,p.2,hp.2,ht,hz,hx,V ∩ arcSquare B,inter_subset_right,
    (measurableSet_toMeasurable _ _).inter hw,?_,?_⟩
  · rw [← Measure.restrict_apply' hw]
    change boundaryMeasure B (toMeasurable (boundaryMeasure B) U) ≤ _
    rwa [measure_toMeasurable]
  · intro q hq hq'
    exact hg q (fun hu => hq' ⟨subset_toMeasurable _ _ hu,hq⟩)

#print axioms arc_area_exact
#print axioms lemma_5_9_measurable
end Helmholtz.Concentration.P1S5Geometry
end
