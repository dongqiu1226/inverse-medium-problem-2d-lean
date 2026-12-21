import CnRectangle

/-!
Appendix A, line 2780. Derive the parameter derivative on compact subrectangles by two uses of the fundamental theorem and Fubini. No bound on derivatives as t approaches extinction is assumed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def openTimes (L : ℝ) := Ioo (0:ℝ) L ×ˢ Icc (0:ℝ) 1

variable {F G : Scalar} {a b t L : ℝ}

theorem enclosed_time {s x : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hx : x ∈ uIcc s t) : x ∈ Icc a b := by
  rcases le_total s t with h|h
  · rw [uIcc_of_le h] at hx
    exact ⟨hs.1.trans hx.1,hx.2.trans ht.2⟩
  · rw [uIcc_of_ge h] at hx
    exact ⟨ht.1.trans hx.1,hx.2.trans hs.2⟩

theorem average_change (hF : ContinuousOn (unpair F) (area a b))
    (hG : ContinuousOn (unpair G) (area a b))
    (hd : ∀ s ∈ Icc a b, ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt (fun y ↦ F y u) (G s u) s)
    {s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    averageU F s - averageU F t =
      prim (averageU (freezeOn a b G)) s - prim (averageU (freezeOn a b G)) t := by
  have hab := ht.1.trans ht.2
  obtain ⟨M,hM⟩ := freeze_bound hab hG
  have hc := freeze_cont hab hG
  have hi (u : ℝ) : Continuous (fun y ↦ freezeOn a b G y u) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hf (x : ℝ) (hx : x ∈ Icc a b) : IntervalIntegrable (F x) volume 0 1 := by
    have he : ContinuousOn (F x) (Icc 0 1) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy ↦ ⟨hx,hy⟩)
    exact (show ContinuousOn (F x) (uIcc 0 1) by
      simpa only [uIcc_of_le zero_le_one] using he).intervalIntegrable
  rw [← integral_prim (average_cont hc hM),average_swap hc hM]
  unfold averageU
  rw [← intervalIntegral.integral_sub (hf s hs) (hf t ht)]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le zero_le_one]
  intro u hu
  have hh (y : ℝ) (hy : y ∈ uIcc t s) :
      HasDerivAt (fun x ↦ F x u) (freezeOn a b G y u) y := by
    have he := enclosed_time ht hs hy
    rw [freezeOn,cut_identity he,pin_identity hu]
    exact hd _ he _ hu
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hh
    ((hi u).intervalIntegrable t s)).symm

theorem average_deriv (hF : ContinuousOn (unpair F) (box L))
    (hG : ContinuousOn (unpair G) (openTimes L))
    (hd : ∀ s ∈ Ioo 0 L, ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt (fun y ↦ F y u) (G s u) s)
    (ht : t ∈ Ioo 0 L) : HasDerivAt (averageU F) (averageU G t) t := by
  let a := t/2
  let b := (t+L)/2
  have ha : 0 < a := half_pos ht.1
  have hb : b < L := by unfold b; linarith [ht.2]
  have h₁ : t ∈ Ioo a b := ⟨half_lt_self ht.1,by unfold b; linarith [ht.2]⟩
  have h₂ := Ioo_subset_Icc_self h₁
  have he : Icc a b ⊆ Ioo 0 L := fun _ hs ↦ ⟨ha.trans_le hs.1,hs.2.trans_lt hb⟩
  have hF' := hF.mono (show area a b ⊆ box L from
    fun _ hz ↦ ⟨Ioo_subset_Icc_self (he hz.1),hz.2⟩)
  have hG' := hG.mono (show area a b ⊆ openTimes L from fun _ hz ↦ ⟨he hz.1,hz.2⟩)
  have hg := freeze_cont (h₂.1.trans h₂.2) hG'
  obtain ⟨M,hM⟩ := freeze_bound (h₂.1.trans h₂.2) hG'
  let H := averageU (freezeOn a b G)
  have hh : HasDerivAt (prim H) (averageU G t) t := by
    rw [← average_eq G h₂]
    exact prim_deriv (average_cont hg hM) t
  apply ((hh.sub_const (prim H t)).const_add (averageU F t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h₁] with s hs
  have hv : averageU F s - averageU F t = prim H s - prim H t :=
    average_change hF' hG' (fun y hy ↦ hd y (he hy)) h₂ (Ioo_subset_Icc_self hs)
  linarith only [hv]

#print axioms enclosed_time
#print axioms average_change
#print axioms average_deriv

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
