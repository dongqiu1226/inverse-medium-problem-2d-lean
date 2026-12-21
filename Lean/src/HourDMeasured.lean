import HourDComparison

/-!
§4.7, C¹,¹ case. Integrate the comparison remainder with dE.
The two retained low terms are controlled after projection, where the
three-leg arguments apply. Their unprojected norms are never estimated
at order h^(3/2).
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.HourD (Operators PhysicalCuts BoundedCuts RowGains BandGains)
open Helmholtz.Nontrapping.EscapeGraph

variable {G : Set Medium} {D : Operators} {a b L h S k₀ A B C H J P d T : ℝ}
  {n m n' m' q q' : Medium} {K K' : Kernel} {e : ℕ → CircleL2}
  {f z F : Signal} {χ : ℝ → ℝ}
  {M N : Signal →L[ℂ] BandData a b} {Y Y' Z : BandData a b}

theorem corrected_band (he : circleBasis e)
    (hp : PhysicalCuts D G T) (hb : BoundedCuts D G T k₀ A)
    (hel : ∀ n ∈ G, Eligible d n) (hn : n ∈ G) (hm : m ∈ G)
    (hn' : n' ∈ G) (hm' : m' ∈ G)
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hk₀ : k₀ ≤ a/h) (hL : 3/2 ≤ L) (hT : L < T)
    (hc : 0 ≤ C) (hC : A*b ≤ C) (hB : 0 ≤ B)
    (hg : BandGains D n m a b h L C) (hg' : BandGains D n' m' a b h L C)
    (hd : DefectCuts n m q h C) (hd' : DefectCuts n' m' q' h C)
    (hw : GreenWindowOn L (D.R m) m q K a b h C) (hw' : GreenWindowOn L (D.R m') m' q' K' a b h C)
    (hf : ‖f-z‖ ≤ C*h^(1/4:ℝ)*S) (hz : ‖z‖ ≤ C*S) (hs : ‖f‖ ≤ S) (hv : onDisk L f)
    (hχ : ∀ E ∈ Icc (a^2) (b^2), |χ E| ≤ B)
    (hZ : ∀ᵐ E ∂bandMeasure a b, Z E = (χ E:ℂ) • fieldData (D.r m) (D.r m') f (Real.sqrt E/h))
    (hY : ∀ᵐ E ∂bandMeasure a b, Y E = lowAngular false L h χ m q K (D.r m) (D.r m') z E)
    (hY' : ∀ᵐ E ∂bandMeasure a b, Y' E = lowAngular true L h χ m' q' K' (D.r m') (D.r m) z E) :
    ∀ᵐ E ∂bandMeasure a b, ‖(Z-Y-Y') E -
      (χ E:ℂ) • fieldData (D.r n) (D.r n') f (Real.sqrt E/h)‖ ≤
        B*(handCost C*h^(3/2:ℝ)*S) := by
  have hS := (norm_nonneg _).trans hs
  have hE : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hE,hZ,hY,hY',Lp.coeFn_sub Z Y,Lp.coeFn_sub (Z-Y) Y']
    with E hi h₀ h₁ h₂ h₃ h₄
  have hband := wave_range ha hh hab hi
  have hr := hg _ hband
  have ht := hg' _ hband
  have hleft := low_comparison he false hp hb hel hn hm ha hab hh hu hk₀ hL hT
    hc hC hS hg hd hw hf hz hi ht.smooth
  have hright := low_comparison he true hp hb hel hn' hm' ha hab hh hu hk₀ hL hT
    hc hC hS hg' hd' hw' hf hz hi hr.smooth
  rw [h₄,Pi.sub_apply,h₃,Pi.sub_apply,h₀,h₁,h₂,lowAngular,lowAngular,← smul_sub,
    ← smul_sub,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hχ E hi) (two_changes he hh hu hc hr ht hv hs hleft hright)
    (norm_nonneg _) hB

theorem restore_projection {W : ℝ} (hh : 0 < h) (hj : 0 ≤ J) (hw : 0 ≤ W)
    (hr : ‖projectBand h M (Z-Y-Y')‖ ≤ P*h^(1/2:ℝ)*(W+S))
    (hy : ‖projectBand h M Y‖ ≤ J*h^(1/2:ℝ)*S)
    (hy' : ‖projectBand h M Y'‖ ≤ J*h^(1/2:ℝ)*S) :
    ‖projectBand h M Z‖ ≤ (P+2*J)*h^(1/2:ℝ)*(W+S) := by
  have he : projectBand h M Z = projectBand h M (Z-Y-Y') + projectBand h M Y +
      projectBand h M Y' := by rw [map_sub,map_sub]; abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add hr hy) hy').trans ?_
  nlinarith [mul_nonneg (mul_nonneg hj (Real.rpow_nonneg hh.le
    (1/2:ℝ))) hw]

theorem measured_c11 (he : circleBasis e)
    (hp : PhysicalCuts D G T) (hb : BoundedCuts D G T k₀ A)
    (hel : ∀ n ∈ G, Eligible d n) (hn : n ∈ G) (hm : m ∈ G)
    (hn' : n' ∈ G) (hm' : m' ∈ G)
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hk₀ : k₀ ≤ a/h) (hL : 3/2 ≤ L) (hT : L < T)
    (hc : 0 ≤ C) (hC : A*b ≤ C) (hB : 0 ≤ B) (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (hg : BandGains D n m a b h L C) (hg' : BandGains D n' m' a b h L C)
    (hd : DefectCuts n m q h C) (hd' : DefectCuts n' m' q' h C)
    (hw : GreenWindowOn L (D.R m) m q K a b h C) (hw' : GreenWindowOn L (D.R m') m' q' K' a b h C)
    (hf : ‖f-z‖ ≤ C*h^(1/4:ℝ)*S) (hz : ‖z‖ ≤ C*S) (hs : ‖f‖ ≤ S) (hv : onDisk L f)
    (hχc : Continuous χ) (hχ : ∀ E ∈ Icc (a^2) (b^2), |χ E| ≤ B)
    (hc' : ContinuousOn (fieldData (D.r n) (D.r n') f) (Ioi 0))
    (hM : ‖M‖ ≤ 4*π*h*P)
    (hZ : ∀ᵐ E ∂bandMeasure a b, N F E = (χ E:ℂ) • fieldData (D.r m) (D.r m') f (Real.sqrt E/h))
    (hY : ∃ Y : BandData a b,
      (∀ᵐ E ∂bandMeasure a b, Y E = lowAngular false L h χ m q K (D.r m) (D.r m') z E) ∧
        ‖projectBand h M Y‖ ≤ J*h^(1/2:ℝ)*S)
    (hY' : ∃ Y : BandData a b,
      (∀ᵐ E ∂bandMeasure a b, Y E = lowAngular true L h χ m' q' K' (D.r m') (D.r m) z E) ∧
        ‖projectBand h M Y‖ ≤ J*h^(1/2:ℝ)*S) :
    ‖gramOperator h M N F‖ ≤ (measuredCost P a b B (handCost C) + 2*J)*h^(1/2:ℝ)*
      (waveBand (dataError (D.r n) (D.r n') f) a b h + S) := by
  obtain ⟨Y,hy,h₁⟩ := hY
  obtain ⟨Y',hy',h₂⟩ := hY'
  have hr := corrected_band he hp hb hel hn hm hn' hm' ha hab hh hu hk₀ hL hT hc hC hB
    hg hg' hd hd' hw hw' hf hz hs hv hχ hZ hy hy'
  have hj : 0 ≤ handCost C := by unfold handCost smoothCost; positivity
  have hm := measured_residual ha hab hh hB hj ((norm_nonneg _).trans hs) hP
    hM hχc hχ hc' (data_integrable ha hh hc' b) (fun k _ => le_abs_self _) hr
  rw [project_gram]
  exact restore_projection hh hJ (mul_nonneg (Real.sqrt_nonneg _) (band_nonneg _ _ _ _))
    hm h₁ h₂

#print axioms corrected_band
#print axioms measured_c11
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
