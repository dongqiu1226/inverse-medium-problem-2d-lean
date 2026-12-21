import HourPacketHalf

/- In the energy band, testing with the two compact rows loses two
powers from the free return. The estimate obtained here is for
the actual half-integrals, with no assumed Stone kernel formula. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter
open scoped Real Topology ContDiff ComplexConjugate InnerProduct
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.HourD (ClassicalFacts PhysicalCuts BoundedCuts Operators)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual (Pure fixedRow)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Direct.Cut (Synthesis)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Coordinates μ} {p : Ω → ℝ} {χ «ω» : ℝ → ℝ}
    {h T S a A b C M d k₀ : ℝ} {Q : Op} {U : ℝ → Op} {m : ℝ → Plane → ℝ}
    {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}

def observed {u : Plane → ℝ} (w : Weights u) (h : ℝ) (V : ℝ → Synthesis) (S : ℝ) (B : Symbol) : ResolvingRows :=
  fun E x => traceRow (V (Real.sqrt E / h)) (w.T (compactRow S B h x))

def averaged (m : ℝ → Plane → ℝ) (B L : Symbol) (S h : ℝ) (χ «ω» : ℝ → ℝ)
    (E : ℝ) (x y : Plane) :=
  jumpFactor * (upperTime h «ω» (clipped S m B L χ h) E x y -
    conj (upperTime h «ω» (clipped S m L B χ h) E y x))

theorem signal_jump (c : ClassicalFacts Y) (lap : FreeLAP Y)
    (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ A)
    (hd : 0 < d) (he : Eligible d (m h)) (hm : m h ∈ G)
    (hM : ∀ x, |m h x - 1| ≤ M)
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hk₀ : k₀ ≤ a/h) (hS : 3/2 < S)
    (w : Weights (m h)) (onto : Function.Surjective Φ) (hp : Measurable p)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (hQ : Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q) (H : Profile χ)
    (hw : ContDiff ℝ 1 «ω») (h0 : «ω» 0 = 1) (ht : 0 ≤ T) (ht' : ∀ t, T ≤ |t| → «ω» t = 0)
    (hC : 0 ≤ C) (hr : freeReturn Y w U Q «ω» a b h T S C)
    (E : ℝ) (hE : E ∈ Icc (a^2) (b^2)) {x y : Signal} (hx : Inside S x) (hy' : Inside S y) :
    ‖(χ E:ℂ)*densityPair h (traceRow (D.V (m h) (Real.sqrt E/h)) (w.T x))
      (traceRow (D.V (m h) (Real.sqrt E/h)) (w.T y)) -
      jumpFactor*bracket (fun v => halfResolvent U h E T «ω» (Q v)) x y‖ ≤
      2*(‖w.T x‖*(transferCost A M b C S * ‖w.T y‖)/E) := by
  let k := Real.sqrt E/h
  have hk := (div_pos ha hh).trans_le (wave_range ha hh hab hE).1
  have hk' := hk₀.trans (wave_range ha hh hab hE).1
  have hkb : h*k ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hh).mp (wave_range ha hh hab hE).2
  have hke : (h*k)^2 = E := energy_parameter hh ((sq_nonneg _).trans hE.1)
  obtain ⟨P,hP⟩ := Helmholtz.WFA2.contrast_exists he.1.continuous he.2.2 (by norm_num)
  have hM' := (abs_nonneg _).trans (hM 0)
  have hn (x : Plane) := hd.trans_le (he.2.1 x)
  have hP' : ‖P‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ hM'
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hP f] with x hx
    rw [hx,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  obtain ⟨Λ,hΛ⟩ := H.compact.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hs (s : ℝ) (ht : |Λ| < |s|) : χ s = 0 := by
    by_contra hv
    exact not_le.mpr ht ((show |s| ≤ Λ from hΛ _ (subset_tsupport χ hv)).trans (le_abs_self Λ))
  obtain ⟨Z,W,_,hz,_,hy⟩ := spectral_cutoffs onto hp |Λ| (abs_nonneg _)
  obtain ⟨J,hj,hj'⟩ := half_stationary w hn onto hp rep ev hz hy (abs_nonneg _) hQ H hs
    hw h0 (ht' T (le_abs_self _)) E
  exact compressed_jump c lap hd he hh hu hk hkb hke hS hP hP'
    (hc.inverse _ hm _ hk) hb.nonneg (hb.resolvent _ hm _ hk') (hb.jump _ hm _ hk')
    hC hn hj hj' (hr E hE) hx hy'

theorem cut_jump (c : ClassicalFacts Y) (lap : FreeLAP Y)
    (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ A)
    (hd : 0 < d) (he : Eligible d (m h)) (hm : m h ∈ G)
    (hM : ∀ x, |m h x - 1| ≤ M)
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hu : h ≤ 1)
    (hk₀ : k₀ ≤ a/h) (hS : 3/2 < S)
    (w : Weights (m h)) (onto : Function.Surjective Φ) (hp : Measurable p)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (hQ : Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q) (H : Profile χ)
    (huQ : ∀ t, (U t).comp Q = P1S4Resolvent.operator m χ h t)
    (hw : ContDiff ℝ 1 «ω») (h0 : «ω» 0 = 1) (ht : 0 ≤ T) (ht' : ∀ t, T ≤ |t| → «ω» t = 0)
    (hC : 0 ≤ C) (hr : freeReturn Y w U Q «ω» a b h T S C)
    (B L : Symbol) (E : ℝ) (hE : E ∈ Icc (a^2) (b^2)) (x y : Plane) :
    ‖(χ E:ℂ)*densityPair h (observed w h (D.V (m h)) S B E x)
      (observed w h (D.V (m h)) S L E y) - averaged m B L S h χ «ω» E x y‖ ≤
      2*(‖w.T (compactRow S B h x)‖*
        (transferCost A M b C S * ‖w.T (compactRow S L h y)‖)/E) := by
  have hc' := signal_jump c lap hc hb hd he hm hM ha hab hh hu hk₀ hS w onto hp rep ev
    hQ H hw h0 ht ht' hC hr E hE (compact_inside S B h x) (compact_inside S L h y)
  obtain ⟨Λ,hΛ⟩ := H.compact.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hs (s : ℝ) (ht : |Λ| < |s|) : χ s = 0 := by
    by_contra hv
    exact not_le.mpr ht ((show |s| ≤ Λ from hΛ _ (subset_tsupport χ hv)).trans (le_abs_self Λ))
  obtain ⟨Z,W,_,hz,_,hy⟩ := spectral_cutoffs onto hp |Λ| (abs_nonneg _)
  have hmat (B L : Symbol) (x y : Plane) :
      inner ℂ (compactRow S B h x) (halfResolvent U h E T «ω» (Q (compactRow S L h y))) =
        upperTime h «ω» (clipped S m B L χ h) E x y := by
    have hi := window_band hQ (fun ξ h => by rw [hs _ h,Complex.ofReal_zero]) (compactRow S L h y)
    refine upper_matrix ?_ (cut_continuous ev hy (abs_nonneg _) hi hw E).1 ht ht'
    intro t
    rw [clipped,← huQ]
    rfl
  rw [bracket,hmat,hmat] at hc'
  exact hc'

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
