import NextA3Pad

/-! The actual hub estimate is pointwise. Pair each insertion error
in L∞ with the other row in L², using contractivity for the enlarged
row. This avoids estimating the support of a smoothed row in space.
The kernel sign in the incoming variable is fixed by conjugation. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter FourierTransform
open scoped Real Topology ContDiff ComplexConjugate SchwartzMap
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.P1S4Actual (Pure physical physical_cont physical_bound near hub_error)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Mask (output output_eq)

variable {m : ℝ → Plane → ℝ} {b e : Symbol} {χ : ℝ → ℝ}
  {h s ρ C : ℝ} {p : Phase} {β : Plane → ℝ} {v : Plane} {U : Plane → ℂ}

theorem conjugate_output (H : Mask β v s) (hh : 0 < h)
    (hi : Integrable U) (u : Signal) (hu : (fun y => u y) =ᵐ[volume] U) (y : Plane) :
    incomingRow (inserted h β u) y =
      conj (output (P1S4Mask.mask H.schwartz h) U y) := by
  have he := HourD.forward_compact U hi u hu
  rw [output_eq (P1S4Mask.mass hh H.schwartz).1 hi,Real.fourierInv_eq',← integral_conj]
  apply integral_congr_ae
  filter_upwards [he] with ξ hξ
  rw [HourD.direct_cyclic] at hξ
  simp only [inserted,filterSpectrum,hξ,map_mul,smul_eq_mul,posPhase,real_inner_comm]
  rfl

structure Insert (β : Plane → ℝ) (U : Plane → ℂ) (h C : ℝ) (u : Signal) : Prop where
  integrable : Integrable (inserted h β u)
  lp : MemLp (incomingRow (inserted h β u)) 2 volume
  raw : rowSize U (C*(h^2)⁻¹)
  approx : rowSize (incomingRow (inserted h β u)) (C*(h^2)⁻¹)
  error : rowCap (fun y => U y - incomingRow (inserted h β u) y) (C*h^2)

theorem insertion (H : Mask β v s) (hh : 0 < h)
    (hc : Continuous U) (hk : HasCompactSupport U)
    (hC : 0 ≤ C) (hsize : rowSize U (C*(h^2)⁻¹))
    (he : ∀ y, ‖output (P1S4Mask.mask H.schwartz h) (fun x => conj (U x)) y -
      conj (U y)‖ ≤ C*h^2) : ∃ u : Signal, Insert β U h C u := by
  let G := fun x => conj (U x)
  have hg : Continuous G := continuous_star.comp hc
  have hG : HasCompactSupport G := hk.comp_left (map_zero (starRingEnd ℂ))
  have hl : MemLp G 2 volume := hg.memLp_of_hasCompactSupport hG
  let u : Signal := hl.toLp G
  have hu : (fun y => u y) =ᵐ[volume] G := hl.coeFn_toLp
  have hu' := signal_bound (by positivity) hsize hu
  obtain ⟨P,hP,hn⟩ := scaled_exists physicalFrame
    (Complex.continuous_ofReal.comp H.smooth.continuous).measurable zero_le_one
    (fun ξ => by simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using H.norm ξ)
  obtain ⟨hi,ha,hp⟩ := inserted_values physical_inverse hh H.smooth.continuous
    H.compact (A:=P) hP u
  have hb : ‖P h u‖ ≤ C*(h^2)⁻¹ :=
    ((P h).le_opNorm u).trans ((mul_le_of_le_one_left (norm_nonneg u) (hn h)).trans hu')
  have hm := (incoming_cont hi).aestronglyMeasurable (μ:=volume)
  refine ⟨u,hi,hp,hsize,row_of_difference hm ?_ hb,⟨hc.aestronglyMeasurable.sub hm,?_⟩⟩
  · filter_upwards [ha] with y hy
    rw [hy,Complex.norm_conj]
  intro y
  dsimp only
  rw [conjugate_output H hh (hg.integrable_of_hasCompactSupport hG) u hu,norm_sub_rev,
    ← Complex.norm_conj,map_sub,starRingEnd_self_apply]
  exact he y

theorem uniform_rows (H : Mask β p.2 s) (hs : 0 < s) (he : near e p s)
    (hr : 0 ≤ ρ) (hsup : Inside ρ e) (hb : Pure b) (hp : Pure e)
    (hχ : Profile χ) (m : ℝ → Plane → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h > 0, ∀ t x, ∃ u : Signal,
      Insert β (fieldKernel m b e χ h t x) h C u := by
  obtain ⟨A,hA,ha⟩ := physical_bound (m:=m) hb hp hχ
  obtain ⟨D,hD,hd⟩ := hub_error (m:=m) hb hp hχ (H.plateau hs he)
    (by positivity) 2
  have hn := band_area_nn hr
  let C := A*bandArea ρ + D
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro h hh t x
  have hc : Continuous (fieldKernel m b e χ h t x) :=
    (physical_cont hb hp hh m χ t).comp (continuous_const.prodMk continuous_id)
  have hzero (y : Plane) (hy : ρ < ‖y‖) : fieldKernel m b e χ h t x y = 0 := by
    have hy' : y ∉ footprint e := fun hy' => hy.not_ge (hsup y hy')
    simp [fieldKernel,Helmholtz.P1S4Actual.physical,P1S4Embed.kernel,hp.fixed_zero hh hy']
  have hk : HasCompactSupport (fieldKernel m b e χ h t x) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:Plane) ρ) ?_
    intro y hy
    exact hzero y (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hy))
  have hraw : rowCap (fieldKernel m b e χ h t x) (A*(h^2)⁻¹) :=
    ⟨hc.aestronglyMeasurable,fun y => ha h hh t (x,y)⟩
  refine insertion H hh hc hk hC.le ?_ ?_
  · have hbnd := controlled_support hr (by positivity) hraw hzero
    refine enlarge_row_size hbnd (by positivity) ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity)
  intro y
  exact (hd h hh t y x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

end Helmholtz.Nontrapping.ShellGain.Late
end
