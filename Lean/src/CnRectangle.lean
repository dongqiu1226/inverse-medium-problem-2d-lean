import CnFlux

/-!
Appendix A. Integrate a continuous function on a closed time-by-angle rectangle by extending its arguments constantly across each edge. This keeps compactness estimates local even when the lifetime of the curve is finite.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def area (a b : ℝ) := Icc a b ×ˢ Icc (0:ℝ) 1
def cut (a b s : ℝ) := max a (min b s)
def freezeOn (a b : ℝ) (F : Scalar) : Scalar := fun s y ↦ F (cut a b s) (pin 1 y)
def averageU (F : Scalar) (s : ℝ) := ∫ y in (0:ℝ)..1, F s y

variable {a b t : ℝ} {F H : Scalar}

theorem cut_mem (h : a ≤ b) (s : ℝ) : cut a b s ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem cut_identity (h : t ∈ Icc a b) : cut a b t = t := by
  rw [cut,min_eq_right h.2,max_eq_right h.1]

theorem freeze_cont (h : a ≤ b) (hc : ContinuousOn (unpair F) (area a b)) :
    Continuous (unpair (freezeOn a b F)) := by
  have hv : Continuous (fun p : ℝ × ℝ ↦ (cut a b p.1,pin 1 p.2)) :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      ((pin_cont _).comp continuous_snd)
  exact hc.comp_continuous hv (fun _ ↦ ⟨cut_mem h _,pin_mem zero_le_one _⟩)

theorem freeze_bound (h : a ≤ b) (hc : ContinuousOn (unpair F) (area a b)) :
    ∃ M : ℝ, ∀ t u, ‖freezeOn a b F t u‖ ≤ M := by
  have hs : IsCompact (area a b) := isCompact_Icc.prod isCompact_Icc
  have hn : (area a b).Nonempty := ⟨(a,0),⟨le_rfl,h⟩,le_rfl,zero_le_one⟩
  obtain ⟨z,_,he⟩ := hs.exists_isMaxOn hn hc.norm
  exact ⟨_,fun t u ↦ he (show (cut a b t,pin 1 u) ∈ area a b from
    ⟨cut_mem h t,pin_mem zero_le_one u⟩)⟩

theorem average_cont {M : ℝ} (hc : Continuous (unpair F))
    (hm : ∀ t u, ‖F t u‖ ≤ M) : Continuous (averageU F) := by
  have h₁ (t : ℝ) : Continuous (F t) := hc.comp (continuous_const.prodMk continuous_id)
  have h₂ (u : ℝ) : Continuous (fun t ↦ F t u) := hc.comp (continuous_id.prodMk continuous_const)
  unfold averageU
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact continuous_of_dominated (F := F) (fun s ↦ (h₁ s).aestronglyMeasurable)
    (fun t ↦ Eventually.of_forall (hm t)) (integrable_const M) (Eventually.of_forall h₂)

theorem average_eq (F : Scalar) (ht : t ∈ Icc a b) :
    averageU (freezeOn a b F) t = averageU F t := by
  unfold averageU
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro y hy
  rw [freezeOn,cut_identity ht,pin_identity hy]

theorem average_local (h : a ≤ b) (hc : ContinuousOn (unpair F) (area a b)) :
    ContinuousOn (averageU F) (Icc a b) := by
  obtain ⟨M,hM⟩ := freeze_bound h hc
  exact (average_cont (freeze_cont h hc) hM).continuousOn.congr
    (fun s hs ↦ (average_eq F hs).symm)

theorem average_swap {M : ℝ} (hc : Continuous (unpair F))
    (hm : ∀ t u, ‖F t u‖ ≤ M) (a b : ℝ) :
    (∫ t in a..b, averageU F t) = ∫ u in (0:ℝ)..1, ∫ t in a..b, F t u := by
  have he (s r : ℝ) (hs : s ≤ r) :
      (∫ t in s..r, averageU F t) = ∫ u in (0:ℝ)..1, ∫ t in s..r, F t u := by
    let μ := volume.restrict (Ioc s r)
    let ν := volume.restrict (Ioc (0:ℝ) 1)
    have hi : Integrable (Function.uncurry F) (μ.prod ν) :=
      (integrable_const M).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hm p.1 p.2)
    unfold averageU
    simp_rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap (f := F) hi
  rcases le_total a b with h|h
  · exact he a b h
  · have hr (g : ℝ → ℝ) : (∫ s in a..b, g s) = -(∫ s in b..a, g s) :=
      by rw [intervalIntegral.integral_symm]
    simp_rw [hr]
    rw [intervalIntegral.integral_neg,he b a h]

#print axioms cut_mem
#print axioms cut_identity
#print axioms freeze_cont
#print axioms freeze_bound
#print axioms average_cont
#print axioms average_eq
#print axioms average_local
#print axioms average_swap

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
