import P1S5SimpleOuter

/-!
Class C. Lemma 5.9, source/main.tex 2084–2094.
The boundary is parametrized by arc length. The change from unit
angles to arc lengths multiplies exceptional area by B squared.
The exceptional set need not be measurable.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000


open Helmholtz.Concentration.Lines.Endpoint (circlePoint)
open Helmholtz.Data (arcPair)
open Helmholtz.Simple (PaperConcentration)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Concentration.BTwo.Ge (SimpleEndpoint)

variable {B e β m : ℝ} {l : ℕ}

def arcDistance (B : ℝ) (u : Helmholtz.Data.Medium) (q : Pair) :=
  distance B (circlePoint B q.1) (circlePoint B q.2) u.n

theorem arc_distance_eq (hb : 0 < B) (u : Helmholtz.Data.Medium) (q : Pair) :
    arcDistance B u q = observed B u (B⁻¹ • q) := by
  simp only [arcDistance,observed,outerPoint,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_inv_cancel_left₀ hb.ne']

theorem arc_bound (hb : 0 < B) (U : Set Pair) :
    boundaryMeasure B ((B⁻¹ • ·) ⁻¹' U) ≤ ENNReal.ofReal (B^2) * arcPair U := by
  let L := 2*Real.pi*B
  let W := Ico 0 L ×ˢ Ico 0 L
  have hw : MeasurableSet W := measurableSet_Ico.prod measurableSet_Ico
  have hc : MeasurableSet canonicalSet := measurableSet_Ico.prod measurableSet_Ico
  have h (s : ℝ) (hs : s ∈ Ico 0 L) : B⁻¹ * s ∈ Helmholtz.Data.angles := by
    exact ⟨mul_nonneg (inv_nonneg.mpr hb.le) hs.1,
      by rw [←div_eq_inv_mul,div_lt_iff₀ hb]; exact hs.2⟩
  have he : ((B⁻¹ • ·) ⁻¹' U) ∩ W ⊆ ((B⁻¹ • ·) ⁻¹' (U ∩ canonicalSet)) := by
    intro q hq
    exact ⟨hq.1,h _ hq.2.1,h _ hq.2.2⟩
  change volume.restrict W _ ≤ _ * volume.restrict canonicalSet U
  rw [Measure.restrict_apply' hw,Measure.restrict_apply' hc]
  apply (measure_mono he).trans
  rw [Measure.addHaar_preimage_smul _ (inv_ne_zero hb.ne')]
  simp [Pair,Module.finrank_prod,inv_pow,abs_of_nonneg (sq_nonneg B)]

theorem arc_of_angle
    (hb : 1 ≤ B)
    (ha : PaperConcentration arcPair (smallClass l β e) twoSize (observed B) m) :
    PaperConcentration (boundaryMeasure B) (smallClass l β e) twoSize (arcDistance B) m := by
  have hb' : 0 < B := by linarith
  intro M hM
  obtain ⟨c,C,r,hc,hC,hr,H⟩ := ha M hM
  have hle : C ≤ B^2 * C := le_mul_of_one_le_left hC.le (one_le_pow₀ hb)
  refine ⟨c,B^2 * C,r,hc,by positivity,hr,?_⟩
  intro h hh hh'
  obtain ⟨p,hp,ht,hz,hx,U,hU,hg⟩ := H h hh hh'
  refine ⟨p,hp,ht.trans (mul_le_mul_of_nonneg_right hle (by positivity)),
    hz,hx,(B⁻¹ • ·) ⁻¹' U,?_,?_⟩
  · apply (arc_bound hb' U).trans
    rw [mul_assoc (B^2),ENNReal.ofReal_mul (sq_nonneg B)]
    exact mul_le_mul_right hU _
  intro q hq
  dsimp only
  rw [arc_distance_eq hb',arc_distance_eq hb']
  exact (hg _ hq).trans (mul_le_mul_of_nonneg_right hle (by positivity))

theorem lemma_5_9 (hS : SimpleEndpoint)
    (hb : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hv : β ≤ 1) (he : 0 < e) :
    PaperConcentration (boundaryMeasure B) (smallClass l β e) twoSize
      (arcDistance B) ((l:ℝ)+β) :=
  arc_of_angle hb (angle_concentration hS hb hm hβ hv he)

#print axioms arc_distance_eq
#print axioms arc_bound
#print axioms arc_of_angle
#print axioms lemma_5_9
end Helmholtz.Concentration.P1S5Geometry
end
