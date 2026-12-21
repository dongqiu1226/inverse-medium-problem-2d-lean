import HourTimeAssembly
import HourDPositive
import ScPositiveRows
import ScKernelMoments

/- Normalization of the observed row against the angular synthesis
operator. Disk truncation occurs on the integration variable and
there is no global L² assertion on an incident plane wave. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter FourierTransform ContinuousLinearMap
open scoped Real Topology ContDiff ComplexConjugate InnerProduct
open Helmholtz.HourD (PhysicalCuts Operators)
open Helmholtz.P1S4Actual (Pure fixedRow)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Nontrapping.EscapeGraph (inverseIntegral posPhase)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Paper.SmoothRows (rightRow weighted left RowFamily angular_pairing evalRow)
open Helmholtz.Radial.Circle (CircleL2)
variable {h S E : ℝ} {B : Symbol} {m : Plane → ℝ} {G : Set (Plane → ℝ)} {D : Operators}

theorem fixed_left (hb : Pure B) (hh : 0 < h) (x : Plane) :
    ∀ᵐ y ∂volume, fixedRow B h x y =
      conj (left h (fun _ _ => 1) (Function.uncurry B) x y) := by
  filter_upwards [hb.fixed_ae hh x] with y hy
  rw [hy,P1S4Mask.row_exact hh,left_formula hh,one_div,← Complex.coe_smul,
    smul_eq_mul,Complex.ofReal_inv,Real.fourier_eq]
  congr 2
  unfold inverseIntegral
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [Circle.smul_def,smul_eq_mul,real_inner_comm ξ,real_inner_smul_left]
  rw [← neg_sub x y,smul_neg,inner_neg_right,neg_neg,← real_inner_comm ξ]
  rfl

def output (S h : ℝ) (B : Symbol) (m : Plane → ℝ) (u : ResolvingRows) : ResolvingRows :=
  fun E x => ∫ y in ball S,
    rightRow h (fun _ _ => 1) (Function.uncurry B) (weighted m (u (Real.sqrt E/h))) x y

set_option maxHeartbeats 800000 in
theorem column_cont (hb : Pure B) (hh : 0 < h) (hm : Continuous m)
    {r : RowFamily} (hr : Continuous r) (x : Plane) :
    Continuous (rightRow h (fun _ _ => 1) (Function.uncurry B) (weighted m r) x) := by
  have hl := left_continuous hb.smooth hb.compact
    (κ:=fun _ _ => 1) continuous_const hh
  have hv : Continuous (left h (fun _ _ => 1) (Function.uncurry B) x) :=
    by
      have hpair : Continuous (fun y : Plane => (x,y)) := continuous_const.prodMk continuous_id
      simpa only [Function.comp_def,Function.uncurry] using! hl.comp hpair
  exact (Complex.continuous_conj.comp hv).smul (hm.sqrt.smul hr)

theorem trace_identity (hd : PhysicalCuts D G S) (hg : m ∈ G)
    (w : Weights m) (hb : Pure B) (hh : 0 < h) (hm : Continuous m)
    (hu : positiveRows (D.r m)) (hE : 0 < E) (x : Plane) :
    observed w h (D.V m) S B E x = output S h B m (D.r m) E x := by
  let k := Real.sqrt E/h
  have hk : 0 < k := div_pos (Real.sqrt_pos.mpr hE) hh
  have hv : Continuous (D.r m k) := continuous_iff_continuousAt.mpr fun y =>
    (hu (y,k) hk).comp (x := y) (f := fun z : Plane => (z,k)) (continuousAt_id.prodMk continuousAt_const)
  have hi := (column_cont hb hh hm hv x).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0:Plane) S)
  have hp : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply ext_inner_right ℂ
  intro g
  rw [output]
  conv_rhs => rw [← inner_conj_symm]
  have hi' : IntegrableOn (rightRow h (fun _ _ => 1) (Function.uncurry B) (weighted m (D.r m k)) x) (ball S) := hi.mono_set Metric.ball_subset_closedBall
  erw [← integral_inner hi',← integral_conj,
    ← integral_indicator measurableSet_ball,observed,traceRow,inner_smul_left,
    Complex.conj_ofReal,adjoint_inner_left,MeasureTheory.L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hd.cut m hg k hk g,w.root (compactRow S B h x),
    restrictDisk_ae S (fixedRow B h x),fixed_left hb hh x] with y hy hw hr hl
  change ((2*π:ℝ):ℂ) * inner ℂ (w.T (compactRow S B h x) y) (D.V m k g y) = _
  simp only [inner_conj_symm]
  erw [hy,hw,compactRow,hr]
  by_cases hs : y ∈ ball S
  · erw [indicator_of_mem hs,indicator_of_mem hs,indicator_of_mem hs,hl,
      angular_pairing (hd.angular m hg k hk y),evalRow,RCLike.inner_apply]
    simp only [rightRow,weighted,← Complex.coe_smul,inner_smul_left,map_mul,
      Complex.conj_ofReal,starRingEnd_apply,star_star]
    simp only [inner_smul_left_eq_smul,Complex.real_smul,Complex.star_def,Complex.conj_ofReal]
    unfold k
    field_simp <;> ring
  have hs' : y ∉ Metric.ball (0 : Plane) S := hs
  simp [indicator_of_notMem hs,indicator_of_notMem hs']

theorem trace_zero (hb : Pure B) (hh : 0 < h) (w : Weights m)
    (V : ℝ → Direct.Cut.Synthesis) {x : Plane} (hx : x ∉ footprint B) (E : ℝ) :
    observed w h V S B E x = 0 := by
  have hz : compactRow S B h x = 0 := by
    apply norm_le_zero_iff.mp
    simpa [hb.fixed_zero hh hx] using compact_norm S B h x
  simp [observed,traceRow,hz]

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
