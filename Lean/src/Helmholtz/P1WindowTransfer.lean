import Helmholtz.P1TravelPair
import Helmholtz.P1InnerTravel
import Helmholtz.P1OutsideCost

/-!
Class C, source/main.tex 3171–3231.
Pass from the disk to arc coordinates on the observation circle.
Every angular sample is accounted for in the two competitor directions.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open Helmholtz.Concentration Set MeasureTheory
open Helmholtz.Data (arcPair Medium)
open scoped ENNReal NNReal
open Classical in
def innerAt (J : ℕ) (μ : MetricJet) (z : Pair) :=
  if z ∈ valid then innerDistance J μ z 1 else 0
open Classical in
def jetAt (J : ℕ) (μ : MetricJet) (j : ℕ) (z : Pair) :=
  if z ∈ valid then distanceCoeff (innerDistance J μ z) j else 0
set_option maxHeartbeats 1400000

variable {J : ℕ} {G : Set Plane} {μ ν : MetricJet} {h M C D : ℝ}

theorem extend_tail (hj : M ≤ (J:ℝ)+1) (hh : 0 < h) (h₁ : h ≤ 1) (hC : 0 ≤ C)
    (hD : C ≤ D) (ht : ∀ z ∈ safe G h, InnerTail J μ z h C) :
    ∀ z ∉ actualBad h (coordinates ⁻¹' G), |innerAt J μ z - jetValue (jetAt J μ) J z| ≤ D*h^M := by
  intro z hz
  by_cases hv : z ∈ valid
  · simp only [innerAt,jetValue,jetAt,if_pos hv]
    refine (ht _ ⟨hv,hz⟩).trans ?_
    have hp := Real.rpow_le_rpow_of_exponent_ge hh h₁ hj
    rw [show (J:ℝ)+1 = ((J+1:ℕ):ℝ) by simp,Real.rpow_natCast] at hp
    exact mul_le_mul hD hp (by positivity) (hC.trans hD)
  have hp := hC.trans hD
  simp only [innerAt,jetValue,jetAt,if_neg hv,Finset.sum_const_zero,sub_zero,abs_zero]
  positivity

theorem extend_series (hh : 0 < h) (hC : 0 ≤ C) (hD : C ≤ D)
    (hs : ∀ z ∈ safe G h, PairSeries J μ ν z h C) :
    ∀ z ∉ actualBad h (coordinates ⁻¹' G), ∀ j ≤ J,
      |jetAt J μ j z - jetAt J ν j z| ≤ D*h^((J:ℝ)+2) := by
  intro z hz j hj
  by_cases hv : z ∈ valid
  · simp only [jetAt,if_pos hv]
    exact ((hs z ⟨hv,hz⟩).2.2 j hj).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  have hp := hC.trans hD
  simp only [jetAt,if_neg hv,sub_zero,abs_zero]
  positivity

theorem arc_transfer {N : ℕ} {L : ℝ≥0} {A B : Charts N L} {T E : ℝ} {u v : Medium}
    {τ σ : Pair → ℝ}
    (hG : MeasurableSet G) (hfin : volume G < ⊤)
    (hj : M ≤ (J:ℝ)+1) (hh : 0 < h) (h₁ : h ≤ 1)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hs : ∀ z ∈ safe G h, PairSeries J μ ν z h C)
    (he : ∀ z : Plane, 1/6 ≤ ‖z‖ → |Real.sqrt (u.n z) - Real.sqrt (v.n z)| ≤
      E*h^((J:ℝ)+2))
    (hu : Decomposition A u v τ σ (innerAt J μ) (innerAt J ν) T)
    (hv : Decomposition B v u σ τ (innerAt J ν) (innerAt J μ) T) :
    ∃ U : Set Pair, arcPair U ≤ ENNReal.ofReal ((N:ℝ)*16*(L:ℝ)^2*volume.real G*h^2) ∧
      ∀ x ∉ U, |τ x - σ x| ≤ ((J:ℝ)+4)*(C+2*E*T)*h^M := by
  have hp : C ≤ C+2*E*T := le_add_of_nonneg_right (by positivity)
  have hr : 2*(E*h^((J:ℝ)+2))*T ≤ (C+2*E*T)*h^(M+1) := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge hh h₁ (by linarith : M+1 ≤ (J:ℝ)+2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C+2*E*T))
    linarith only [mul_nonneg hC (by positivity : 0 ≤ h^((J:ℝ)+2))]
  exact two_extensions (μ := arcPair) Measure.restrict_le_self hG hfin
    (by linarith : M ≤ (J:ℝ)+2) (hC.trans hp) hh h₁
    (extend_tail hj hh h₁ hC hp (fun z hz => (hs z hz).1))
    (extend_tail hj hh h₁ hC hp (fun z hz => (hs z hz).2.1))
    (extend_series hh hC hp hs)
    (decomp_transfer hT (by positivity) he hr hu)
    (decomp_transfer hT (by positivity) (fun z hz => by rw [abs_sub_comm]; exact he z hz) hr hv)

#print axioms extend_tail
#print axioms extend_series
#print axioms arc_transfer
end Helmholtz.P1ChordArea
end
