import HourReturnJump

/- The loss from the free return is bilinear in the two sources.
The real divided difference cancels before the absolute value. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Real Topology InnerProduct ComplexConjugate ContDiff
open Helmholtz.Direct.Cut (Jump Resolvent Synthesis)
open Helmholtz.WaveWindow.Control (Canonical Contrast Eligible)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.P1S4Profile (Profile)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Coordinates μ} {p : Ω → ℝ} {χ «ω» : ℝ → ℝ}
    {Λ h E T S k a A b C M : ℝ} {P Q H : Op} {U : ℝ → Op} {m : Plane → ℝ}
    {Y : Radial.Profile} {R V : Resolvent} {Z : Synthesis} {w : Weights m}

def bracket (F : Signal → Signal) (x y : Signal) :=
  inner ℂ x (F y) - conj (inner ℂ y (F x))

theorem bracket_symm {J : Op} (hj : SymmetricMap J) (F : Signal → Signal) (x y : Signal) :
    bracket (fun u => F u + J u) x y = bracket F x y := by
  rw [bracket,bracket,inner_add_right,inner_add_right,map_add,inner_conj_symm (J x) y,hj]
  ring

theorem bracket_error (hj : Jump R Z) (hh : 0 < h) {lambda₀ : ℝ}
    {F : Signal → Signal} {x y : Signal}
    (hx : ‖outgoingPair w R h lambda₀ x y - inner ℂ x (F y)‖ ≤ C)
    (hy : ‖outgoingPair w R h lambda₀ y x - inner ℂ y (F x)‖ ≤ C) :
    ‖(lambda₀:ℂ)*densityPair h (traceRow Z (w.T x)) (traceRow Z (w.T y)) -
      jumpFactor*bracket F x y‖ ≤ 2*C := by
  have he : (lambda₀:ℂ)*densityPair h (traceRow Z (w.T x)) (traceRow Z (w.T y)) =
      jumpFactor * (outgoingPair w R h lambda₀ x y - conj (outgoingPair w R h lambda₀ y x)) := by
    rw [normalized_mixed hj hh]
    simp only [outgoingPair,map_mul,map_inv₀,map_pow,Complex.conj_ofReal]
    ring
  rw [he,← mul_sub,bracket,sub_sub_sub_comm,← map_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) jump_bound).trans ?_
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hx (by rwa [RCLike.norm_conj]))

theorem compressed_jump (c : ClassicalFacts Y) (lap : FreeLAP Y) (ha : 0 < a)
    (he : Eligible a m) (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hb : h*k ≤ b)
    (hE : (h*k)^2 = E) (hS : 3/2 < S) (hp : Contrast m 1 V) (hP : ‖V‖ ≤ M)
    (hr : Canonical R m k S) (hA : 0 ≤ A) (hR : ‖R‖ ≤ A/k) (hj : Jump R Z)
    (hc : 0 ≤ C) (hn : ∀ x, 0 < m x)
    {J : Op} (hs : SymmetricMap J)
    (hg : ∀ v, stationary m h (E:ℂ) (w.B (halfResolvent U h E T «ω» (H v) + J v))
      ((χ E:ℂ) • w.T v + remainderSource w U H «ω» h E T (w.T v)))
    (hf : ∀ f, Inside S f → freeSmall Y S k h C f (remainderSource w U H «ω» h E T f))
    {x y : Signal} (hx : Inside S x) (hy : Inside S y) :
    ‖(χ E:ℂ)*densityPair h (traceRow Z (w.T x)) (traceRow Z (w.T y)) -
      jumpFactor*bracket (fun v => halfResolvent U h E T «ω» (H v)) x y‖ ≤
      2*(‖w.T x‖*(transferCost A M b C S * ‖w.T y‖)/E) := by
  have hb' (s t : Signal) (hs : Inside S s) (ht : Inside S t) :=
    half_pair (y:=t) w hh hk hE hs hn (χ E)
      (scaled_lap c lap ha he hh hu hk hb hE hS hp hP hr hA hR hc
        (ht.root w) (hg t) (hf _ (ht.root w)))
  rw [← bracket_symm hs]
  refine bracket_error hj hh (hb' x y hx hy) ?_
  exact (hb' y x hy hx).trans_eq (by ring)

theorem upper_matrix {W : Kernel} {x y : Plane} {g f : Signal}
    (hW : ∀ t, W t x y = inner ℂ g (U t (H f)))
    (hi : Continuous (cutDrive U h E «ω» (H f)))
    (ht : 0 ≤ T) (hs : ∀ t, T ≤ |t| → «ω» t = 0) :
    inner ℂ g (halfResolvent U h E T «ω» (H f)) = upperTime h «ω» W E x y := by
  rw [halfResolvent,intervalIntegral.integral_of_le ht,
    ← integral_inner (hi.intervalIntegrable 0 T).1,upperTime,
    ← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioi,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h₁ : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from h₁)]
    by_cases h₂ : t ≤ T
    · rw [indicator_of_mem (show t ∈ Ioc 0 T from ⟨h₁,h₂⟩),cut_identity,inner_smul_right,
        timeIntegrand,hW,oscillation]
      ring
    rw [indicator_of_notMem (show t ∉ Ioc 0 T from fun h => h₂ h.2)]
    simp [timeIntegrand,hs t (by linarith [le_abs_self t])]
  · rw [indicator_of_notMem (show t ∉ Ioc 0 T from fun h => h₁ h.1),
      indicator_of_notMem (show t ∉ Ioi 0 from h₁),mul_zero]

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
