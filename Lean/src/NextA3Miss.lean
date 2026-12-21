import NextA3Kernel
import HourPolarJump
import HourGramFields
import ScGeometricMiss

/-! Work with the actual h-dependent flow, in reverse time, on both
legs. The two approximations may have distinct limiting coefficients.
Only the two cutoffs need to be localized for the pair estimate. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open scoped ComplexConjugate
open Set Filter MeasureTheory
open scoped Real Topology ContDiff InnerProduct
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1S4Reference
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.P1Path (Flow)
open Helmholtz.Interfaces (Smoothing Trajectory LimitUniqueness separatedAt)
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph

variable {m : ℝ → Plane → ℝ} {n : Fn} {T r d : ℝ} {χ : ℝ → ℝ}
    {z : Phase} {Ψ : ℝ → Flow} {Φ : Flow} {b e : Symbol} {p : Phase}

theorem reverse_separated (M : Motion m) (hd : 0 < d) (hr : 2*d ≤ r)
    (b e : Symbol) (χ : ℝ → ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t,
      ¬ FlowNear (m h) r t (tsupport (Function.uncurry b)) (tsupport (Function.uncurry e)) →
      separatedAt m M.flow (fun _ => lift e) (fun _ => lift b) χ d h t := by
  filter_upwards [M.solves] with h hflow t hmiss x y hx hy _
  obtain ⟨u,hu,hu'⟩ := hx
  obtain ⟨v,hv,hv'⟩ := hy
  by_contra! hh
  apply hmiss
  refine ⟨_,trajectory_actual (hflow x),u,lifted_subset b hu,v,lifted_subset e hv,?_,?_⟩
  · rw [show M.flow h 0 x = x from (hflow x).1]
    linarith
  exact (dist_triangle _ y v).trans (by linarith)

theorem reverse_miss (cal : Calculus) (M : Motion m)
    (hT : 0 ≤ T) (hd : 0 < d) (hr : 2*d ≤ r)
    (hb : Pure b) (he : Pure e) (hs : near b z d) (he' : near e p d)
    (H : Profile χ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T →
      ¬ FlowNear (m h) r (-t) (tsupport (Function.uncurry b)) (tsupport (Function.uncurry e)) →
      ∀ x y, ‖fieldKernel m b e χ h t x y‖ ≤ C*h^N := by
  have ch := (cal m _ _ _ _ χ T d M.smooth he.cutoff hb.cutoff H hT hd).charts M.smooth M.flow
  have rapid := P1S4Global.rapid m M.smooth M.unique M.flow M.solves _ _ χ _ hT hd ch
  obtain ⟨C,hC,hk⟩ := (pair_data m T H he hb hs he').point_rapid rapid N
  refine ⟨C,hC,?_⟩
  filter_upwards [hk,reverse_separated M hd hr b e χ] with h hk' hu t ht hn x y
  have ht' : |-t| ≤ T := by rwa [abs_neg]
  rw [← TimeGap.reverse_kernel m χ b e h t x y,Complex.norm_conj]
  exact hk' (-t) ht' (hu (-t) hn) (y,x)

variable {b' e' : Symbol} {m' : ℝ → Plane → ℝ} {q : Phase} {τ : ℝ} {α «ω» : ℝ → ℝ}

/-- A witness must have a single common travel time. No point of the
space integral can contribute unless the input footprints meet. -/
def Keeps (n n' : Fn) (r τ T : ℝ) (b b' e e' : Symbol) : Prop :=
  (footprint e ∩ footprint e').Nonempty ∧
    ∃ t : ℝ, τ ≤ |t| ∧ |t| ≤ T ∧
      FlowNear n r (-t) (tsupport (Function.uncurry b)) (tsupport (Function.uncurry e)) ∧
      FlowNear n' r t (tsupport (Function.uncurry b')) (tsupport (Function.uncurry e'))

theorem discard_product (cal : Calculus) (M : Motion m) (M' : Motion m')
    (hT : 0 ≤ T) (hd : 0 < d) (hr : 2*d ≤ r)
    (hb : Pure b) (hb' : Pure b') (he : Pure e) (he' : Pure e')
    (hs : near b z d) (hs' : near b' z d) (hk : near e p d) (hk' : near e' q d)
    (H : Profile χ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ¬ Keeps (m h) (m' h) r τ T b b' e e' →
      ∀ t : ℝ, τ ≤ |t| → |t| ≤ T →
      ∀ x y, ‖fieldKernel m b e χ h t x y * fieldKernel m' b' e' χ h (-t) x y‖ ≤ C*h^N := by
  obtain ⟨A,hA,h₁⟩ := reverse_miss cal M hT hd hr hb he hs hk H (N+2)
  obtain ⟨B,hB,h₂⟩ := reverse_miss cal M' hT hd hr hb' he' hs' hk' H (N+2)
  obtain ⟨U,hU,h₃⟩ := physical_bound (m:=m) hb he H
  obtain ⟨V,hV,h₄⟩ := physical_bound (m:=m') hb' he' H
  refine ⟨A*V+U*B,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂] with h h0 hu hv hno t ht ht' x y
  have hpos : 0 < h := h0
  by_cases hy : y ∈ footprint e
  · by_cases hy' : y ∈ footprint e'
    · rw [norm_mul]
      by_cases ha' : FlowNear (m h) r (-t) (tsupport (Function.uncurry b))
          (tsupport (Function.uncurry e))
      · have hn : ¬ FlowNear (m' h) r (- -t) (tsupport (Function.uncurry b'))
            (tsupport (Function.uncurry e')) := by
          rw [neg_neg]
          exact fun h' => hno ⟨⟨y,hy,hy'⟩,t,ht,ht',ha',h'⟩
        refine (mul_le_mul (h₃ h hpos t (x,y)) (hv (-t) (by rwa [abs_neg]) hn x y)
          (norm_nonneg _) (by positivity)).trans ?_
        rw [pow_add,add_mul]
        exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by field_simp <;> ring))
      refine (mul_le_mul (hu t ht' ha' x y) (h₄ h hpos (-t) (x,y))
        (norm_nonneg _) (by positivity)).trans ?_
      rw [pow_add,add_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by field_simp <;> ring)) (by positivity)
    simp only [fieldKernel,Helmholtz.P1S4Actual.physical,P1S4Embed.kernel,he'.fixed_zero hpos hy',map_zero,
      inner_zero_right,mul_zero,norm_zero]
    positivity
  simp only [fieldKernel,Helmholtz.P1S4Actual.physical,P1S4Embed.kernel,he.fixed_zero hpos hy,map_zero,
    inner_zero_right,zero_mul,norm_zero]
  positivity

theorem discard_integral {C D h : ℝ} {W V : Kernel}
    (hh : 0 < h) (hC : 0 < C) (hD : 0 < D) (N : ℕ)
    (hω : Continuous «ω») (ha : Continuous α) (hleft : ∀ t, |t| < τ → α t = 1)
    (hweight : ∀ t ∈ Icc (-T) T, |longWeight «ω» α t| ≤ D)
    (hw : joint W) (hv : joint V)
    (hp : ∀ t : ℝ, τ ≤ |t| → |t| ≤ T → ∀ x y, ‖W t x y * V (-t) x y‖ ≤ C*h^N)
    (x y : Plane) :
    ‖piece h T (longWeight «ω» α) W V x y‖ ≤
      (volume (Icc (-T) T)).toReal * (D*C/(2*π)) * h^(N+1) := by
  have h1 : Continuous (longWeight «ω» α) := (continuous_const.sub ha).mul (hω.pow 2)
  have hi := piece_integrable h T h1 hw hv x y
  let A := D*C/(2*π) * h^(N+1)
  have hi' : IntegrableOn (fun _ : ℝ ↦ A) (Icc (-T) T) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm hi' ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rcases lt_or_ge |t| τ with hl|hl
    · simpa [pieceIntegrand,longWeight,hleft _ hl] using (show 0 ≤ A by unfold A; positivity)
    rw [pieceIntegrand,mul_assoc _ (W t x y),norm_mul,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < h/(2*π))]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hweight _ ht) (by positivity))
      (hp t hl (abs_le.mpr ht) x y) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold A
    rw [pow_succ]
    ring
  rw [setIntegral_const,smul_eq_mul,Measure.real]
  unfold A
  ring

end Helmholtz.Nontrapping.ShellGain.Late
end
