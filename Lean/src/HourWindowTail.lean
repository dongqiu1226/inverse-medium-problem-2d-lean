import HourCfcWindow
import ScNestedWindow

/- Both endpoints use the same physical spatial rows as the first
part of the diagonal argument. Endpoint norms cost h⁻¹ each and the
time inversion costs h⁻¹. Three extra integrations absorb all three. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Filter Set MeasureTheory
open scoped Real Topology ContDiff InnerProduct
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual (Pure fixedRow)
open Helmholtz.P1S4Resolvent (resolves resolvent)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Interfaces (Smoothing)

variable {χ «ω» : ℝ → ℝ} {J : Set ℝ} {m : ℝ → Plane → ℝ} {b d : Symbol}

theorem field_tail (hm : Smoothing m) (hb : Pure b) (hd : Pure d) (H : Profile χ)
    (hw : ContDiff ℝ ∞ «ω») (hk : HasCompactSupport «ω»)
    (hj : IsOpen J) (hs : tsupport χ ⊆ J) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ∉ J, ∀ x y,
      ‖timeKernel h «ω» (fieldKernel m b d χ h) E x y‖ ≤ K*h^n*(1+|E|)^(-(n:ℝ)) := by
  obtain ⟨δ,hδ,hg⟩ := margin H hj hs
  obtain ⟨X,hX,hx⟩ := hb.row_norm
  obtain ⟨Y,hY,hy⟩ := hd.row_norm
  obtain ⟨C,hC,hc⟩ := response_decay H hδ hg hw hk (n+3)
  refine ⟨X*Y*C/(2*π),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,resolves hm] with h hh hJ E hE x y
  have hp : 0 < h := hh
  rw [response_matrix H hw.continuous hk m hJ.2 hp,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*h)]
  have hv := hc _ hJ.2 h hp E hE
  have hv' : ‖response (resolvent (m h) h) χ «ω» h E‖ ≤ C*h^(n+3)/(1+|E|)^n :=
    hv.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.le_add_right n 3)))
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul (hx h hp x) ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hv' (hy h hp y) (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by positivity))) (by positivity)).trans_eq ?_
  rw [pow_add,Real.rpow_neg (by positivity),Real.rpow_natCast] <;>
    field_simp <;> ring

theorem full_window {a b₀ A : ℝ} (hm : Smoothing m) (hb : Pure b) (hd : Pure d)
    (H : Profile χ) (hw : ContDiff ℝ ∞ «ω») (hk : HasCompactSupport «ω»)
    (hj : IsOpen J) (hs : tsupport χ ⊆ J) (hj' : J ⊆ Icc (a^2) (b₀^2))
    (n : ℕ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ R S : ResolvingRows,
      (∀ E ∈ J, ∀ x y, ‖(χ E:ℂ)*densityPair h (R E x) (S E y) -
        timeKernel h «ω» (fieldKernel m b d χ h) E x y‖ ≤ A*h^(n+1)) →
      windowLoss a b₀ h n K χ «ω» R S (fieldKernel m b d χ h) := by
  obtain ⟨D,hD,hf⟩ := field_tail hm hb hd H hw hk hj hs (n+2)
  refine ⟨A+D,by positivity,?_⟩
  filter_upwards [hf,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h ht hh hh' R S hin
  refine density_window hj' hs hh (le_of_lt hh') hA hD (Nat.cast_nonneg _) ?_ ?_
  · intro E hE x y
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Real.rpow_natCast]
    exact hin E hE x y
  · intro E hE x y
    have he : (n:ℝ)+2 = ((n+2:ℕ):ℝ) := by push_cast;ring
    rw [he,Real.rpow_natCast]
    exact ht E hE x y

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
