import HourDTransfer

/-!
One-sided physical kernel used by Lemma 4.7. The propagation input
concerns only the free field of the ω' source. In particular it does
not mention an outgoing variable-coefficient resolvent or its gap
from a half propagator. All cut and spectral losses are explicit.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Radial (Profile)
open Helmholtz.Direct.Cut (Medium Resolvent)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.WaveWindow.Control (Eligible Contrast)
open Helmholtz.HourD (ClassicalFacts Operators PhysicalCuts BoundedCuts)

def windowCost (A M b C S B F δ : ℝ) :=
  transferCost A M b C S + b^2*(B*((1+F)/δ)*B)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Φ : Coordinates μ} {p : Ω → ℝ} {χ «ω» : ℝ → ℝ} {H : Profile}
  {δ Λ h T A B M C S F J L d k₀ a b : ℝ} {Q X : Op} {U : ℝ → Op}
  {m q : Medium} {G : Set Medium} {D : Operators} {V : Kernel}

def freeReturn (H : Profile) (w : Weights m) (U : ℝ → Op) (Q : Op)
    («ω» : ℝ → ℝ) (a b h T S C : ℝ) : Prop :=
  ∀ E ∈ Icc (a^2) (b^2), ∀ f : Signal, (∀ᵐ y : Plane, y ∉ ball S → f y = 0) →
    freeSmall H S (Real.sqrt E/h) h C f (remainderSource w U Q «ω» h E T f)

theorem windowCost_nn (hA : 0 ≤ A) (hM : 0 ≤ M) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hd : 0 < δ) (S : ℝ) :
    0 ≤ windowCost A M b C S B F δ :=
  add_nonneg (transfer_cost_nn hA hM hb hc _) (by positivity)

theorem physical_window (c : ClassicalFacts H) (lap : FreeLAP H)
    (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ A)
    (hd : 0 < d) (he : Eligible d m) (hm : m ∈ G)
    (hM : ∀ x, |m x - 1| ≤ M)
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hk₀ : k₀ ≤ a/h) (hS : 2 < S) (hq : Continuous q)
    (w : Weights m) (hB : ‖w.B‖ ≤ B)
    (onto : Function.Surjective Φ) (hp : Measurable p)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (hQ : Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q) (hχ : Measurable χ)
    (hF : 0 ≤ F) (hF' : ∀ s, |χ s| ≤ F) (hΛ : 0 ≤ Λ) (hs : ∀ s, Λ < |s| → χ s = 0)
    (hδ : 0 < δ) (hone : ∀ E ∈ Icc (a^2) (b^2), ∀ s, |s-E| < δ → χ s = 1)
    (hw : ContDiff ℝ 1 «ω») (h0 : «ω» 0 = 1) (ht : 0 ≤ T) (ht' : ∀ t, T ≤ |t| → «ω» t = 0)
    (hj : joint V) (hv : KernelOf V (fun t => (U t).comp Q)) (hl : ∀ t x y, ‖V t x y‖ ≤ L)
    (hC : 0 ≤ C) (hr : freeReturn H w U Q «ω» a b h T S C)
    (hJ : windowCost A M b C S B F δ ≤ J) :
    ∃ W : Kernel, GreenWindow (D.R m) m q W a b h J ∧ joint W ∧
      ∀ E x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → W E x y = upperTime h «ω» V E x y := by
  let r := (2+S)/2
  have hSr : r < S := by unfold r; linarith
  obtain ⟨η,hη⟩ := plateau_exists (show (0:ℝ) < 2 by norm_num) (show 2 < r by unfold r; linarith)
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
  refine ⟨windowField η h «ω» V,localized_window hη hx hX he.1.continuous hn hq hv hj hl
    hw.continuous ht' ht (spectral_norm_one ev) hcont (hj'.trans hJ) w ?_ ?_⟩
  · intro E hE
    exact hb.restriction m hm _ (hk₀.trans (wave_range ha hh hab hE).1) _ _ (by linarith) hS
  intro E hE f
  let k := Real.sqrt E/h
  have hk := (div_pos ha hh).trans_le (wave_range ha hh hab hE).1
  have hk' := hk₀.trans (wave_range ha hh hab hE).1
  have hkb : h*k ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hh).mp (wave_range ha hh hab hE).2
  have hke : (h*k)^2 = E := energy_parameter hh ((sq_nonneg _).trans hE.1)
  have hf : ∀ᵐ y : Plane, y ∉ ball S → X f y = 0 := by
    filter_upwards [hx f] with y hy hs
    have hy' : r ≤ ‖y‖ := hSr.le.trans (le_of_not_gt (mt mem_ball.mpr hs))
    simp [hy,hη.2.2.2.2 _ hy']
  obtain ⟨v,hv',hst⟩ := corrected_graph w hn hB onto hp rep ev hz hy hΛ hQ hχ hF hF'
    hs hδ (hone E hE) hw h0 (ht' T (le_abs_self _)) (X f)
  have hg := lap_gain c lap hd he hh hu hk hkb hke (by linarith : 3/2 < S) hP hP'
    (hc.inverse m hm _ hk) hb.nonneg (hb.resolvent m hm _ hk') hC hf hst (hr E hE _ hf)
  exact (localize_gain hSr hη hx hX hE
    (transfer_cost_nn hb.nonneg hM' (ha.le.trans hab) hC S) (by positivity) hv' hg).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))

#print axioms windowCost_nn
#print axioms physical_window
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
