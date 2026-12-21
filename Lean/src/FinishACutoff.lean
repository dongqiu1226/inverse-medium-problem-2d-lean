import FinishAOperands

/-! The two cases of Interfaces.Cutoff. Bounds for the separate
derivatives are synchronized only up to the requested order. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff Real
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {Q : Quantizer} {b : Kernel} {B : ℝ → Op}

theorem cutoff_operator (p : Left Q) (q : Cutoff b B) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Q h (b h) = B h := by
  obtain ⟨⟨K,hK,h⟩,_,hc⟩ := q
  rcases hc with ⟨⟨L,hL,hy⟩,he⟩ | he
  · filter_upwards [eventually_range,h,hy,he] with t r hm ht hh
    refine p.fourier _ r.1 _ _ hm.1 ?_ hh
    exact (hK.prod hL).of_isClosed_subset (isClosed_tsupport _) (fun z hz =>
      ⟨hm.2 z hz,ht z hz⟩)
  filter_upwards [eventually_range,h,he] with t r hm hh
  exact p.spatial _ r.1 _ _ hm.1 hh

theorem cutoff_jets (q : Cutoff b B) (N : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j ≤ N, ∀ z,
      ‖iteratedFDeriv ℝ j (b h) z‖ ≤ C := by
  induction N with
  | zero =>
    obtain ⟨C,hC,hq⟩ := q.2.1 0
    refine ⟨C,hC,?_⟩
    filter_upwards [hq] with h hs j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hs
  | succ N ih =>
    obtain ⟨D,hD,hd⟩ := ih
    obtain ⟨C,hC,hc⟩ := q.2.1 (N+1)
    refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
    filter_upwards [hd,hc] with h u v j hj z
    rcases Nat.eq_or_lt_of_le hj with rfl | hi
    · exact (v z).trans (le_max_left _ _)
    exact (u j (by omega) z).trans (le_max_right _ _)

theorem cutoffs (g : Composition Q) (p : Left Q) (q : Cutoff b B) :
    Expands Q (fun h X S => X = B h ∧ S = tsupport (b h)) := by
  apply expands g
  intro n N
  obtain ⟨C,hC,hq⟩ := cutoff_jets q N
  obtain ⟨_,_,hs⟩ := q.1
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_range,hq,hs,cutoff_operator p q] with h r hu hm ht X S hx
  obtain ⟨rfl,rfl⟩ := hx
  refine exactly r n hC.le (isClosed_tsupport _) ⟨hm.1,subset_tsupport _,?_⟩ ht
  intro j hj z
  exact (r.contract hm.1 j z).trans (hu j hj _)

end Helmholtz.StaticConstruction.Standard.Fixed
end
