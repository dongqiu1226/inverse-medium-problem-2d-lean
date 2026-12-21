import FinishDLongPoint

/-! The short kernel uses the actual spatial multiplier λ in both
slots. Compare it to a wide momentum cutoff before integrating,
uniformly in x and y. Cyclic time costs three powers of h. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open Set MeasureTheory Filter
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.P1S4Actual
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.P1ShortJoin (Term integrated)

variable {h T S : ℝ} {m n : ℝ → Plane → ℝ} {χ a : ℝ → ℝ}
    {l : Plane → ℝ} {b L R : Symbol}

def restrictedKernel (m n : ℝ → Plane → ℝ) (b : Symbol) (χ a : ℝ → ℝ)
    (l : Plane → ℝ) (h : ℝ) (x y : Plane) :=
  integrated (restricted m n b b χ (fun y => (l y:ℂ)) (cyclic a)) h (x,y)

theorem cut_integrable {u v : Term} {«ω» : ℝ → ℂ} (hh : 0 < h)
    (hu : ContinuousThree (u h)) (hv : ContinuousThree (v h)) (hc : Continuous «ω»)
    (hk : HasCompactSupport «ω») (x y : Plane) :
    Integrable (fun t => Helmholtz.P1S4Short.cut «ω» u v h x y t) := by
  have hF : Continuous (fun t => Helmholtz.P1S4Short.cut «ω» u v h x y t) :=
    (continuous_cut hu hv hc).comp (show Continuous (fun t : ℝ => ((x,y),t)) by fun_prop)
  apply hF.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (hk.isCompact.image (continuous_const.mul continuous_id :
    Continuous (fun t => h⁻¹*t)))
  intro t ht
  have hz : «ω» (h*t) = 0 := by
    by_contra hn
    exact ht ⟨h*t,subset_tsupport _ hn,inv_mul_cancel_left₀ hh.ne' _⟩
  simp [Helmholtz.P1S4Short.cut,hz]

theorem exact_short (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Pure b) (hi : Late.Inside 2 b) (hl : plateau l (21/16) (23/16))
    (ha : ContDiff ℝ 1 a) (ht : ∀ t, a t ≠ 0 → |t| ≤ T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      kernelAction (restrictedOp m n b b χ a l h) (restrictedKernel m n b χ a l h) ∧
      Continuous (Function.uncurry (restrictedKernel m n b χ a l h)) ∧
      supportedPair Late.diskTwo (restrictedKernel m n b χ a l h) := by
  have hc := Complex.continuous_ofReal.comp hl.1.continuous
  have hk : HasCompactSupport (fun z => (l z:ℂ)) := (plateau_compact hl).comp_left
    Complex.ofReal_zero
  have hu := (core_freezing hm H hb).1
  have hv := (core_freezing hn H hb).1
  have hneg : Continuous (Neg.neg : ℝ → ℝ) := continuous_id.neg
  filter_upwards [self_mem_nhdsWithin,hu,hu.continuous hc continuous_id,
    hv.continuous hc hneg,hu.support hb hk id] with h hh hx hu' hv' hsup
  have hpos : 0 < h := hh
  refine ⟨integral_action hpos hu' hv' (cyclic_cont ha).continuous (cyclic_compact ht) hsup,
    integrated_cont hpos hu' hv' (cyclic_cont ha).continuous (cyclic_compact ht),?_⟩
  rintro x y (hx'|hy)
  · have hout : x ∉ footprint b := fun hz => hx' (hi.subset hz)
    simp [restrictedKernel,integrated,restricted,Helmholtz.P1S4Short.cut,twist,hx.2.support hx.1 hout]
  have hy' : 2 < ‖y‖ := by simpa [Late.diskTwo,Metric.mem_closedBall] using hy
  simp [restrictedKernel,integrated,restricted,Helmholtz.P1S4Short.cut,twist,Late.mask_zero hl y hy'.le]

theorem short_pointwise (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Pure b) (hL : Pure L) (hR : Pure R) (hs : ∀ x ∈ footprint b, ‖x‖+1 ≤ S)
    (hl : plateau l (21/16) (23/16)) (hw : Broad m χ T S L) (hz : Broad n χ T S R)
    (ha : ContDiff ℝ 1 a) (ht : ∀ t, a t ≠ 0 → |t| ≤ T) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y,
      ‖restrictedKernel m n b χ a l h x y -
        Late.partK m n b b (trim l L) (trim l R) χ a T h x y‖ ≤ h^k := by
  have hc := Complex.continuous_ofReal.comp hl.1.continuous
  have hk : HasCompactSupport (fun z => (l z:ℂ)) := (plateau_compact hl).comp_left
    Complex.ofReal_zero
  have hneg : Continuous (Neg.neg : ℝ → ℝ) := continuous_id.neg
  have he := Late.trim_pure hl.1 hL
  have hf := Late.trim_pure hl.1 hR
  have hu := (core_freezing hm H hb).1
  have hv := core_freezing hn H hb
  obtain ⟨U,hU,hu'⟩ := twist_bound hv.2.1 hc hk Neg.neg
  obtain ⟨V,hV,hv'⟩ := paired_bound m hb he H
  obtain ⟨A,hA,h₁⟩ := input_point_gain hm H hb hL hs hl hw (k+1+3)
  obtain ⟨Z,hZ,h₂⟩ := input_point_gain hn H hb hR hs hl hz (k+1+3)
  let D := A*U+V*Z
  have hd : 0 ≤ D := by unfold D; positivity
  have hω := (cyclic_cont ha).continuous
  have hω' := cyclic_compact ht
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,hu',hv',hu.continuous hc continuous_id,
    hv.1.continuous hc hneg,paired_cont hm H hb he continuous_id,paired_cont hn H hb hf hneg,
    Late.small_cost (timeMass (cyclic a)*D)]
    with h hh hx hy hU' hV' h₃ h₄ h₅ h₆ h₇ x y
  have hp : 0 < h := hh
  let F := fun t => restrictedRow m b χ l id h x y t * restrictedRow n b χ l Neg.neg h x y t -
    pairedRow m b L χ l id h x y t * pairedRow n b R χ l Neg.neg h x y t
  have herr (t : ℝ) (ht' : cyclic a (h*t) ≠ 0) : ‖F t‖ ≤ D*h^(k+1+3) := by
    have hs' := ht (2*π*(h*t)) (fun he' => ht' (by simp [cyclic,he']))
    have ht₁ : |h*tau (id t)| ≤ T := by
      rwa [show h*tau (id t) = 2*π*(h*t) by unfold tau; simp only [id_eq]; ring]
    have ht₂ : |h*tau (-t)| ≤ T := by
      rwa [show h*tau (-t) = -(2*π*(h*t)) by unfold tau; ring,abs_neg]
    have eq : F t =
        (restrictedRow m b χ l id h x y t - pairedRow m b L χ l id h x y t) *
          restrictedRow n b χ l Neg.neg h x y t +
        pairedRow m b L χ l id h x y t *
          (restrictedRow n b χ l Neg.neg h x y t - pairedRow n b R χ l Neg.neg h x y t) :=
      by unfold F; ring
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hx id t ht₁ x y) (hU' x y t)
      (norm_nonneg _) (by positivity)) (mul_le_mul (hV' x y t) (hy Neg.neg t ht₂ x y)
      (norm_nonneg _) hV.le)).trans_eq ?_
    unfold D
    ring
  unfold restrictedKernel Late.partK
  rw [← short_integrated hp ht,restricted,two,integrated,integrated,← mul_sub]
  erw [← integral_sub (cut_integrable hp h₃ h₄ hω hω' x y) (cut_integrable hp h₅ h₆ hω hω' x y)]
  simp only [Helmholtz.P1S4Short.cut,← mul_sub]
  exact (time_loss hp hd hω hω' (F:=F) (k+1) herr).trans (Late.absorb_order hp h₇ k)

end Helmholtz.Nontrapping.ShellGain.Early
end
