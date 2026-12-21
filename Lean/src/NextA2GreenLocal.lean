import NextA2GreenGap

/-! Localize a window with the two physical pseudodifferential
cutoffs. The spectral O(1) gap is retained separately from their
time-integrated matrix error. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Radial (Profile)
open Helmholtz.Direct.Cut (Medium Resolvent)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.WaveWindow.Control (Eligible Contrast)
open Helmholtz.HourD (ClassicalFacts Operators PhysicalCuts BoundedCuts)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Φ : Coordinates μ} {p : Ω → ℝ} {χ «ω» : ℝ → ℝ} {H : Profile}
  {δ Λ h T A B M C S F J L d k₀ a b : ℝ} {Q X : Op} {U : ℝ → Op}
  {m q : Medium} {G : Set Medium} {D : Operators} {V : Kernel}

theorem localized_physical {N : ℝ → Op} {R : Op} {W Z₀ : ℝ} (c : ClassicalFacts H) (lap : FreeLAP H)
    (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ A)
    (hd : 0 < d) (he : Eligible d m) (hm : m ∈ G)
    (hM : ∀ x, |m x - 1| ≤ M)
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hk₀ : k₀ ≤ a/h) (hS : 3 < S) (hq : Continuous q)
    (w : Weights m) (hB : ‖w.B‖ ≤ B)
    (onto : Function.Surjective Φ) (hp : Measurable p)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (hQ : Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q) (hχ : Measurable χ)
    (hF : 0 ≤ F) (hF' : ∀ s, |χ s| ≤ F) (hΛ : 0 ≤ Λ) (hs : ∀ s, Λ < |s| → χ s = 0)
    (hδ : 0 < δ) (hone : ∀ E ∈ Icc (a^2) (b^2), ∀ s, |s-E| < δ → χ s = 1)
    (hw : ContDiff ℝ 1 «ω») (h0 : «ω» 0 = 1) (ht : 0 ≤ T) (ht' : ∀ t, T ≤ |t| → «ω» t = 0)
    (hj : joint V) (hv : KernelOf V (fun t => (N t).comp R)) (hl : ∀ t x y, ‖V t x y‖ ≤ L)
    (hu' : ∀ t, ‖N t‖ ≤ 1) (hn' : ∀ f, Continuous (fun t => N t (R f)))
    (hclose : TimeGap.PairClose U N Q R T h Z₀)
    (hW : ∀ t, |«ω» t| ≤ W) (hZ : 0 ≤ Z₀)
    (hC : 0 ≤ C) (hr : freeReturn H w U Q «ω» a b h T S C)
    (hJ : windowCost A M b C S B F δ + b^2*(W*Z₀*T*B^2) ≤ J) :
    ∃ W : Kernel, GreenWindow (D.R m) m q W a b h J ∧ joint W ∧
      ∀ E x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → W E x y = upperTime h «ω» V E x y := by
  have hSr : 3 < S := hS
  obtain ⟨η,hη⟩ := plateau_exists (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) < 3 by norm_num)
  obtain ⟨X,hX,hx⟩ := spatial_map hη.1.continuous.measurable zero_le_one
    (fun y => (abs_of_nonneg (hη.2.1 y).1).le.trans (hη.2.1 y).2)
  obtain ⟨P,hP⟩ := Helmholtz.WFA2.contrast_exists he.1.continuous he.2.2 (by norm_num)
  have hM' := (abs_nonneg _).trans (hM 0)
  have hB' := (norm_nonneg _).trans hB
  have hn (x : Plane) := hd.trans_le (he.2.1 x)
  have hP' : ‖P‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ hM'
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hP f] with x hx
    rw [hx,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  obtain ⟨Z,Y,_,hz,_,hy⟩ := spectral_cutoffs onto hp Λ hΛ
  have hcont (f) : Continuous (fun t => U t (Q f)) :=
    window_strong ev hy hΛ hQ (fun ξ ht => by rw [hs _ ht,Complex.ofReal_zero]) f
  have hj' := windowCost_nn hb.nonneg hM' (ha.le.trans hab) hC hB' hF hδ S
  have hW' := (abs_nonneg _).trans (hW 0)
  have hJ' : 0 ≤ J := le_trans (add_nonneg hj' (by positivity)) hJ
  refine ⟨windowField η h «ω» V,localized_window hη hx hX he.1.continuous hn hq hv hj hl
    hw.continuous ht' ht hu' hn' hJ' w ?_ ?_⟩
  · intro E hE
    exact hb.restriction m hm _ (hk₀.trans (wave_range ha hh hab hE).1) _ _ (by linarith) (by linarith)
  intro E hE f k
  have hk := (div_pos ha hh).trans_le (wave_range ha hh hab hE).1
  have hk' := hk₀.trans (wave_range ha hh hab hE).1
  have hkb : h*k ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hh).mp (wave_range ha hh hab hE).2
  have hke : (h*k)^2 = E := energy_parameter hh ((sq_nonneg _).trans hE.1)
  have hf : ∀ᵐ y : Plane, y ∉ ball S → X f y = 0 := by
    filter_upwards [hx f] with y hy hs
    have hy' : 3 ≤ ‖y‖ := hSr.le.trans (le_of_not_gt (mt mem_ball.mpr hs))
    simp [hy,hη.2.2.2.2 _ hy']
  obtain ⟨v,hv',hst⟩ := corrected_graph w hn hB onto hp rep ev hz hy hΛ hQ hχ hF hF'
    hs hδ (hone E hE) hw h0 (ht' T (le_abs_self _)) (X f)
  have hg := lap_gain c lap hd he hh hu hk hkb hke (by linarith : 3/2 < S) hP hP'
    (hc.inverse m hm _ hk) hb.nonneg (hb.resolvent m hm _ hk') hC hf hst (hr E hE _ hf)
  have h₁ := localize_gain hSr hη hx hX hE
    (transfer_cost_nn hb.nonneg hM' (ha.le.trans hab) hC S) (by positivity) hv' hg
  have h₂ := TimeGap.weighted_close hη hx hX w hB hE hh ht hw.continuous hW hZ
    hcont hn' hclose f
  let u := (E:ℂ) • w.B (halfResolvent U h E T «ω» (Q (w.B (X f))))
  rw [show outgoing k (D.R m k) (X f) - (E:ℂ) • w.B (halfResolvent N h E T «ω» (R (w.B (X f)))) =
    (outgoing k (D.R m k) (X f) - u) +
      (u - (E:ℂ) • w.B (halfResolvent N h E T «ω» (R (w.B (X f))))) by abel,map_add]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans
    (by rw [← add_mul];exact mul_le_mul_of_nonneg_right hJ (norm_nonneg _)))

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
