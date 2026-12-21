import HourJumpWindow

/- The exponent lost by the two spatial rows is independent of the
order of the desired time estimate. Keep all constants uniform in h. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Filter Set MeasureTheory
open scoped Real Topology InnerProduct ContDiff ComplexConjugate
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Interfaces (Smoothing)
variable {χ «ω» : ℝ → ℝ} {m : ℝ → Plane → ℝ} {B L : Symbol} {S a b A F M K h : ℝ}

theorem averaged_loss (H : Profile χ) (hm : Smoothing m) (hb : Pure B) (hl : Pure L)
    (hs : ∀ x ∈ footprint B, ‖x‖ + 1 ≤ S) (ht : ∀ x ∈ footprint L, ‖x‖ + 1 ≤ S)
    (hw : Continuous «ω») (hk : HasCompactSupport «ω») (he : ∀ t, «ω» (-t) = «ω» t) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E x y,
      ‖averaged m B L S h χ «ω» E x y - timeKernel h «ω» (fieldKernel m B L χ h) E x y‖ ≤ D*h^n := by
  obtain ⟨X,hX,hx⟩ := upper_loss H hm hb hl hs ht hw hk n
  obtain ⟨Y,hY,hy⟩ := upper_loss H hm hl hb ht hs hw hk n
  refine ⟨X+Y,by positivity,?_⟩
  filter_upwards [hx,hy,self_mem_nhdsWithin,P1S4Resolvent.resolves hm] with h u v hh hr E x y
  have hp : 0 < h := hh
  have hc : Continuous (P1S4Resolvent.operator m χ h) := time_cont H hp _ hr.2
  have hi := time_integrable (W:=fieldKernel m B L χ h) hw hk h E x y
    (continuous_const.inner (hc.clm_apply continuous_const))
  rw [averaged,← half_times hp hi,reverse_time he,← mul_sub,norm_mul,
    sub_sub_sub_comm,add_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) jump_bound).trans
    ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
  · rw [norm_sub_rev]
    exact u E x y
  · rw [← map_sub,Complex.norm_conj,norm_sub_rev]
    exact v E y x

theorem weighted_rows (hb : Pure B) (hl : Pure L) (S : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hA : 0 ≤ A) (hM : 0 ≤ M) (hF : 0 ≤ F) (hK : 0 ≤ K)
    (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h > 0, ∀ W : Op, ‖W‖ ≤ F → ∀ E ∈ Icc (a^2) (b^2), ∀ x y,
      2*(‖W (compactRow S B h x)‖*
        (transferCost A M b (K*h^(n+3)) S * ‖W (compactRow S L h y)‖)/E) ≤ D*h^(n+1) := by
  obtain ⟨X,hX,hx⟩ := hb.row_norm
  obtain ⟨Y,hY,hy⟩ := hl.row_norm
  have hb' := ha.trans_le hab
  have hd := transfer_cost_nn hA hM hb'.le hK S
  refine ⟨2*(F*X*(transferCost A M b K S*(F*Y))/a^2),by positivity,?_⟩
  intro h hh W hW E hE x y
  have hu := (W.le_opNorm _).trans
    (mul_le_mul hW ((compact_norm S B h x).trans (hx h hh x)) (norm_nonneg _) hF)
  have hv := (W.le_opNorm _).trans
    (mul_le_mul hW ((compact_norm S L h y).trans (hy h hh y)) (norm_nonneg _) hF)
  have hq := transfer_cost_nn hA hM hb'.le (mul_nonneg hK (pow_nonneg hh.le (n+3))) S
  calc
    _ ≤ 2*(F*(X/h)*(transferCost A M b (K*h^(n+3)) S*(F*(Y/h)))/a^2) := by
      gcongr <;> first | exact hE.1 | exact hu | exact hv
    _ = _ := by
      unfold transferCost
      rw [pow_add,pow_succ]
      field_simp <;> ring
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
