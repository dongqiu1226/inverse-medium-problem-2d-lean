import ScCommutator825

/-!
Lemma 4.2, equations (825) and (868). Extend the
fixed-symbol estimates to continuously varying observation
times. A single smooth compact family in (t,x,p) gives a
single Fourier envelope and a bound at each moment order.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


abbrev ClockSymbol := ℝ → Phase → ℝ

structure RegularClock (a : ClockSymbol) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry a)
  compact : HasCompactSupport (Function.uncurry a)

variable {a : ClockSymbol}

theorem clock_freeze (ha : RegularClock a) (t : ℝ) : Regular (a t) := by
  have hc := (show IsCompact (tsupport (Function.uncurry a)) from ha.compact).image
    continuous_snd
  refine ⟨ha.smooth.comp (contDiff_const.prodMk contDiff_id),
    hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)⟩
  intro z hz
  exact ⟨(t,z),subset_closure (show Function.uncurry a (t,z) ≠ 0 from hz),rfl⟩

theorem clock_step (ha : RegularClock a) (v : Phase) :
    RegularClock (fun t ↦ symStep (a t) v) := by
  let g := Function.uncurry a
  have he : Function.uncurry (fun t ↦ symStep (a t) v) =
      fun z : ℝ × Phase ↦ fderiv ℝ g z ((0:ℝ),v) := by
    funext z
    have h₀ : HasDerivAt (fun s : ℝ ↦ z.2+s • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z.2
    have h₁ := (hasDerivAt_const (0:ℝ) z.1).prodMk h₀
    have h₂ := ((ha.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) h₁
    have h₃ := (((clock_freeze ha z.1).smooth.differentiable (by simp)) _).hasFDerivAt
      |>.comp_hasDerivAt (0:ℝ) h₀
    simpa only [zero_smul,add_zero,Prod.mk.eta] using! h₃.unique h₂
  have hs : ContDiff ℝ ∞ (fderiv ℝ g) := ha.smooth.fderiv_right (by simp)
  have hc : HasCompactSupport (fderiv ℝ g) := ha.compact.fderiv ℝ
  constructor
  · rw [he]
    exact hs.clm_apply contDiff_const
  rw [he]
  refine (show IsCompact (tsupport (fderiv ℝ g)) from hc).of_isClosed_subset
    isClosed_closure (closure_mono ?_)
  intro z hz he'
  exact hz (by dsimp only; rw [show fderiv ℝ g z = 0 from he']; rfl)

theorem clock_product (ha : RegularClock a) {b : Phase → ℝ} (hb : ContDiff ℝ ∞ b) :
    RegularClock (fun t z ↦ b z*a t z) := by
  refine ⟨(hb.comp contDiff_snd).mul ha.smooth,
    (show IsCompact (tsupport (Function.uncurry a)) from ha.compact).of_isClosed_subset
      isClosed_closure (closure_mono ?_)⟩
  intro z hz he
  exact hz (show b z.2*a z.1 z.2 = 0 by rw [show a z.1 z.2 = 0 from he,mul_zero])

theorem clock_envelope (ha : RegularClock a) :
    ∃ b : Plane → ℝ, Integrable b ∧ ∀ t x p, ‖(a t (x,p):ℂ)‖ ≤ b p := by
  classical
  have hc : IsCompact (tsupport (Function.uncurry a)) := ha.compact
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn ha.smooth.continuous.continuousOn
  let S := (fun q : ℝ × Phase ↦ q.2.2) '' tsupport (Function.uncurry a)
  have hs : IsCompact S := hc.image continuous_snd.snd
  let b := S.indicator (fun _ ↦ max D 0)
  refine ⟨b,(integrable_indicator_iff hs.measurableSet).mpr
    (continuous_const.continuousOn.integrableOn_compact hs),?_⟩
  intro t x p
  rw [Complex.norm_real]
  by_cases h : a t (x,p) = 0
  · rw [h,norm_zero]
    by_cases hp : p ∈ S
    · simpa [b,hp] using (le_max_right D 0)
    simp [b,hp]
  have hz : (t,x,p) ∈ tsupport (Function.uncurry a) := subset_closure h
  rw [show b p = max D 0 from indicator_of_mem (show p ∈ S from ⟨_,hz,rfl⟩) _]
  exact (hD _ hz).trans (le_max_left _ _)


theorem clock_direction (ha : RegularClock a) (v : Plane) (t : ℝ) :
    complexPhaseSymbol (symStep (a t) (0,v)) =
      symbolDiff (complexPhaseSymbol (a t)) v := by
  funext z
  have he := Complex.ofRealCLM.hasFDerivAt.comp z
    (((clock_freeze ha t).smooth.differentiable (by simp)) z).hasFDerivAt
  unfold symbolDiff
  change _ = fderiv ℝ (Complex.ofRealCLM ∘ a t) z ((0:Plane),v)
  rw [he.fderiv]
  rfl

theorem clock_moment (n : ℕ) (ha : RegularClock a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x z, ‖z‖^n *
      ‖inverseIntegral (symbolRow (complexPhaseSymbol (a t)) x) z‖ ≤ C := by
  classical
  induction n generalizing a with
  | zero =>
    obtain ⟨b,hb,h⟩ := clock_envelope ha
    refine ⟨|∫ p, b p|+1,by positivity,?_⟩
    intro t x z
    rw [pow_zero,one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul,phase_norm,one_mul]
    obtain ⟨hc,hk⟩ := complex_symbol_data (clock_freeze ha t).smooth (clock_freeze ha t).compact
    have hi := (row_symbol_smooth hc x).continuous.integrable_of_hasCompactSupport (μ:=volume)
      (row_symbol_compact hk x)
    exact (integral_mono hi.norm hb (h t x)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  | succ n ih =>
    obtain ⟨s,hs⟩ := test_directions
    choose C hc hb using fun v : Plane ↦ ih (clock_step ha (0,v))
    have hsum : 0 ≤ ∑ v ∈ s, C v := Finset.sum_nonneg fun v _ ↦ (hc v).le
    refine ⟨(∑ v ∈ s, C v)+1,by positivity,?_⟩
    intro t x z
    by_cases hz : z = 0
    · simp only [hz,norm_zero,zero_pow (Nat.succ_ne_zero n),zero_mul]; positivity
    obtain ⟨v,hv,hproj⟩ := hs z hz
    obtain ⟨hs',hk⟩ := complex_symbol_data (clock_freeze ha t).smooth (clock_freeze ha t).compact
    let q := symbolRow (complexPhaseSymbol (a t)) x
    calc
      _ = ‖z‖^n * (‖z‖ * ‖inverseIntegral q z‖) := by rw [pow_succ,mul_assoc]
      _ ≤ ‖z‖^n * (‖phaseRate z v‖ * ‖inverseIntegral q z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hproj (norm_nonneg _))
          (by positivity)
      _ = ‖z‖^n * ‖inverseIntegral (symbolRow
          (complexPhaseSymbol (symStep (a t) (0,v))) x) z‖ := by
        rw [clock_direction ha, symbol_diff_row hs',inverse_direction (row_symbol_smooth hs' x)
          (row_symbol_compact hk x),norm_mul,norm_neg]
      _ ≤ C v := hb v t x z
      _ ≤ _ := (Finset.single_le_sum (f := C) (fun i _ ↦ (hc i).le) hv).trans
        (le_add_of_nonneg_right zero_le_one)

#print axioms clock_freeze
#print axioms clock_step
#print axioms clock_product
#print axioms clock_envelope
#print axioms clock_direction
#print axioms clock_moment

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
