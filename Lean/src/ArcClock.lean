import EnergyCalibration
import TravelPaths

/- Positive regularization of arclength permits stopping points on
a competitor. Its endpoint normalizations hold as equalities for
each ε. The derivative of the competing curve is needed only in
the open interval. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

open BTwo

def arcClamp (t : ℝ) := max 0 (min 1 t)

theorem clamp_hits (t : ℝ) : arcClamp t ∈ seg :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_fixed {t : ℝ} (ht : t ∈ seg) : arcClamp t = t := by
  rw [arcClamp,min_eq_right ht.2,max_eq_right ht.1]

def normalized (l : ℝ → ℝ) (ε : ℝ) (t : ℝ) :=
  (∫ u in (0:ℝ)..t, l (arcClamp u)+ε) / ((∫ u in (0:ℝ)..1, l u)+ε)

theorem normalized_speed {l : ℝ → ℝ} (hl : ContinuousOn l seg)
    (hp : ∀ t ∈ seg, 0 ≤ l t) {ε : ℝ} (hε : 0 < ε) :
    let L := (∫ u in (0:ℝ)..1, l u)+ε
    let s := normalized l ε
    0 < L ∧ Continuous s ∧ s 0 = 0 ∧ s 1 = 1 ∧
      MapsTo s seg seg ∧ ∀ t ∈ seg, HasDerivAt s ((l t+ε)/L) t := by
  let L := (∫ u in (0:ℝ)..1, l u)+ε
  let s := normalized l ε
  let g := fun t => l (arcClamp t)+ε
  have hi : 0 ≤ ∫ u in (0:ℝ)..1, l u :=
    intervalIntegral.integral_nonneg zero_le_one hp
  have hL : 0 < L := add_pos_of_nonneg_of_pos hi hε
  have hc : Continuous arcClamp := by unfold arcClamp; fun_prop
  have hg : Continuous g := (hl.comp_continuous hc clamp_hits).add continuous_const
  have hd (t : ℝ) : HasDerivAt s (g t/L) t := by
    exact (intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).div_const L
  have h₀ : s 0 = 0 := by simp [s,normalized]
  have he : (∫ t in (0:ℝ)..1, g t) = L := by
    have hu : (∫ t in (0:ℝ)..1, g t) = ∫ t in (0:ℝ)..1, l t + ε := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change l (arcClamp t) + ε = l t + ε
      rw [clamp_fixed ht]
    rw [hu,intervalIntegral.integral_add (segment_integrable hl) intervalIntegrable_const]
    simp [L]
  have h₁ : s 1 = 1 := by
    change (∫ u in (0:ℝ)..1, g u)/L = 1
    rw [he,div_self hL.ne']
  have hm : Monotone s := monotone_scalar fun t => ⟨_,hd t,
    div_nonneg (add_nonneg (hp _ (clamp_hits t)) hε.le) hL.le⟩
  refine ⟨hL,continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt,h₀,h₁,?_,?_⟩
  · intro t ht
    exact ⟨h₀.symm.trans_le (hm ht.1),(hm ht.2).trans_eq h₁⟩
  intro t ht
  simpa only [g,clamp_fixed ht] using hd t

theorem cost_continuous {m : Plane → ℝ} (hm : Continuous m)
    {γ : ℝ → Plane} {x y : Plane} (h : path x y γ) :
    ContinuousOn (cost m γ) seg :=
  (hm.comp_continuousOn h.1.continuousOn).sqrt.mul h.velocity_cont.norm

theorem cost_nonnegative (m : Plane → ℝ) (γ : ℝ → Plane) (u : ℝ) :
    0 ≤ cost m γ u := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem interior_velocity {γ : ℝ → Plane} {x y : Plane} (h : path x y γ)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt γ (velocity γ t) t :=
  (h.1.differentiableOn one_ne_zero t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

#print axioms clamp_hits
#print axioms clamp_fixed
#print axioms normalized_speed
#print axioms cost_continuous
#print axioms cost_nonnegative
#print axioms interior_velocity
end Helmholtz.Concentration.Virial
end
