import FinishB1Rigidity
import NextB1Complete

/-! Lemma 5.4. Retain both estimates for the same travel-time gap
and the same splitting on every frequency k ≥ 1. The frequency below
the parametrix threshold is treated separately, using the common
ceiling and the actual optical rigidity estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.PhaseBand
open Set MeasureTheory Filter Metric
open Helmholtz.Data
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand Helmholtz.Simple.OpticalEstimate
open Helmholtz.Simple.OpticalComparison (period opticalL2)
open scoped Real
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {F : Forward} {m k₀ k : ℝ}
    {s : Survey} {o : Observation} {a b : Medium}

def principal (o : Observation) (s : Survey) :=
  wholeCost o.degree o.β s.b o.H o.W o.M o.c o.B o.C o.U o.V o.P

def price (o : Observation) (s : Survey) (k₀ : ℝ) :=
  max (o.price s) (period s.b * o.W * k₀^2)

theorem price_pos (o : Observation) (s : Survey) (k₀ : ℝ) : 0 < price o s k₀ :=
  (o.positive s).trans_le (le_max_left _ _)

theorem price_ge (o : Observation) (s : Survey) (k₀ : ℝ) : principal o s ≤ price o s k₀ :=
  (show principal o s ≤ o.price s from le_max_right _ _).trans (le_max_left _ _)

theorem rigidity (h : o.Sound s S F m k₀) (ha : a ∈ S) (hb : b ∈ S) :
    2*π*‖opticalL2 a s.b - opticalL2 b s.b‖^2 ≤
      PhaseLift.energy (period s.b) (tangent (timeGap s a b)) := by
  obtain ⟨_,_,hx,h₁⟩ := h.family a ha
  obtain ⟨_,_,hy,h₂⟩ := h.family b hb
  exact Rigidity.rigidity_L2 (s.hd.trans s.hb) hx hy h₁ h₂

theorem preliminary (h : o.Sound s S F m k₀) (ha : a ∈ S) (hb : b ∈ S) :
    energyError a b ≤ price o s k₀ * (twoNorm (period s.b) (timeGap s a b))^((4:ℝ)/5) := by
  have hs := s.hd.trans s.hb
  have h₀ := zero_lt_one.trans hs
  have hL : 0 < period s.b := by unfold period; positivity
  have hu : UpperPair s.b o.P a b := fun z hz => ⟨h.ceiling a ha z hz,h.ceiling b hb z hz⟩
  have hv : IsDifference (contrast a b) a b := ⟨contrast_ae a b,contrast_supported a b⟩
  have hx := physical_four_fifths hs hu hv hL o.hM (h.regularity a ha b hb).1
    (time_period s a b).1 (rigidity h ha hb)
  have hp : physicalCost o.P (period s.b) o.M ≤ principal o s := le_max_left _ _
  exact hx.trans (mul_le_mul_of_nonneg_right (hp.trans (price_ge o s k₀))
    (Real.rpow_nonneg (two_nonneg _ _) _))

theorem above (h : o.Sound s S F m k₀) (hm : 5 ≤ m) (ha : a ∈ S) (hb : b ∈ S)
    (hk : 0 < k) (hk' : k₀ ≤ k) :
    let D := mismatch F a b k+k⁻¹
    twoNorm (period s.b) (timeGap s a b) ≤ price o s k₀ * (D/k + D^(m+1)) ∧
      SplitAt (period s.b) k D m (price o s k₀) (timeGap s a b) := by
  have ht := mismatch_nonneg F a b k
  have hp := add_pos_of_nonneg_of_pos ht (inv_pos.mpr hk)
  obtain ⟨A,r,R,hA,hR⟩ := h.traces a ha k hk'
  obtain ⟨B,q,Q,hB,hQ⟩ := h.traces b hb k hk'
  obtain ⟨hi,hf⟩ := h.measurement a ha b hb k hk'
  obtain ⟨hw,hd,hl⟩ := h.regularity a ha b hb
  have hshort := short_same o.hρ (h.short a ha) (h.short b hb)
  have he (t : ℝ) : times s a t t = times s b t t :=
    hshort (t,t) (by simpa only [away,mem_setOf_eq,dist_self,not_le] using o.hρ)
  have hu : UpperPair s.b o.P a b := fun z hz => ⟨h.ceiling a ha z hz,h.ceiling b hb z hz⟩
  have hv : IsDifference (contrast a b) a b := ⟨contrast_ae a b,contrast_supported a b⟩
  obtain ⟨_,hy,_,hs⟩ := PhaseLift.Single.phaseband (s.hd.trans s.hb) o.hβ o.hH o.hW
    o.hM (hm.trans_eq h.exponent) o.hc o.hU o.hV hu hv hk ht hw hd (time_period s a b) hl
    he (away_measurable (boundary_continuous s.b) o.ρ) hshort hA hB hi hR hQ hf (rigidity h ha hb)
  dsimp only
  rw [h.exponent]
  exact ⟨hy.trans (mul_le_mul_of_nonneg_right (price_ge o s k₀) (by positivity)),
    hs.grow hk hp (price_ge o s k₀)⟩

theorem prior_bound {w : Phase} {L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hw : PhaseLift.Joint w) (hb : ∀ x y, |w x y| ≤ W) :
    twoNorm L w ≤ L*W := by
  apply (sq_le_sq₀ (two_nonneg _ _) (mul_nonneg hL hW)).mp
  rw [two_sq hL hw,mul_pow,← box_const]
  unfold PhaseLift.energy
  apply PhaseLift.box_mono (G:=sqP w) (H:=fun _ _ => W^2) (joint_sq hw) continuous_const hL
  intro x _ y _
  change w x y ^ 2 ≤ W ^ 2
  rw [← sq_abs (w x y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x y) _

theorem below (h : o.Sound s S F m k₀) (ha : a ∈ S) (hb : b ∈ S)
    (hk : 0 < k) (hk' : k ≤ k₀) :
    let D := mismatch F a b k+k⁻¹
    twoNorm (period s.b) (timeGap s a b) ≤ price o s k₀ * (D/k + D^(m+1)) ∧
      SplitAt (period s.b) k D m (price o s k₀) (timeGap s a b) := by
  let w := timeGap s a b
  let D := mismatch F a b k+k⁻¹
  let L := period s.b
  let C := price o s k₀
  have hc : 0 < C := price_pos _ _ _
  have ht := mismatch_nonneg F a b k
  have hp : 0 < D := add_pos_of_nonneg_of_pos ht (inv_pos.mpr hk)
  have h₀ := zero_lt_one.trans (s.hd.trans s.hb)
  have hL : 0 ≤ L := by unfold L period; positivity
  obtain ⟨hr,_,hw⟩ := h.regularity a ha b hb
  have hj : PhaseLift.Joint w := (regular_first hr).1
  have hy : twoNorm L w ≤ L*o.W := prior_bound hL o.hW hj hw
  change twoNorm L w ≤ C * (D/k + D^(m+1)) ∧ SplitAt L k D m C w
  have he : twoNorm L w ≤ C*D/k := by
    apply (le_div_iff₀ hk).mpr
    calc
      _ ≤ C*k⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ hk,mul_assoc,← sq]
        exact (mul_le_mul hy (pow_le_pow_left₀ hk.le hk' 2) (sq_nonneg _)
          (mul_nonneg hL o.hW)).trans (le_max_right _ _)
      _ ≤ C*D := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) hc.le
  constructor
  · exact he.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc.le)
  obtain ⟨hu,hv,hs⟩ := zero_norms L
  refine ⟨w,0,(add_zero _).symm,hj,regular_zero,Or.inl ⟨rfl,rfl⟩,he,?_,?_⟩
  · rw [hu,hv,add_zero]
    positivity
  rw [hs]
  positivity

#print axioms above
#print axioms below
#print axioms preliminary
end Helmholtz.Simple.Upper.Incoming.Boundary.PhaseBand
end
