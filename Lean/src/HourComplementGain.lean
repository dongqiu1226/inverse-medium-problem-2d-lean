import HourTestRapid

/- Apply the compactly tested jump to the defect. The spectral
window is one on the measurement band; no division by a small
spectral cutoff occurs. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Real InnerProduct ComplexConjugate Topology ContDiff
open Helmholtz.Direct.Cut (Synthesis)
open Helmholtz.HourD (Operators)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.P1S4Actual (Pure fixedOp)
open Helmholtz.Interfaces (Smoothing)
variable {Y : Radial.Profile} {D : Operators} {G : Set (Plane → ℝ)}
    {a b S T k₀ d A F M K L C J h E : ℝ} {B : Symbol}
    {χ «ω» : ℝ → ℝ} {m : ℝ → Plane → ℝ}

def budget (A M b K S F L a J C T : ℝ) :=
  8*π^2*(2*(F*L*(transferCost A M b K S*(F*L))/a^2)+2*(J*C*T))

theorem expense (ha : 0 < a) (hab : a ≤ b) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hF : 0 ≤ F) (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C) (hJ : 0 ≤ J) (ht : 0 ≤ T)
    (hh : 0 < h) (hu : h ≤ 1) (he : E ∈ Icc (a^2) (b^2))
    (n : ℕ) {r v : ℝ} (hr : 0 ≤ r) (hv : v ≤ F*(L/h*r)) (hv' : 0 ≤ v) :
    (8*π^2*h^2)*(2*(v*(transferCost A M b (K*h^(2*n+3)) S*v)/E) +
      2*(J/h*(C*h^(2*n+2)*r^2)*T)) ≤
        budget A M b K S F L a J C T * h^(2*n)*r^2 := by
  have hb := ha.trans_le hab
  have hf := transfer_cost_nn hA hM hb.le hK S
  have hk := transfer_cost_nn hA hM hb.le (mul_nonneg hK (pow_nonneg hh.le (2*n+3))) S
  have hc : 0 ≤ budget A M b K S F L a J C T := by unfold budget; positivity
  calc
    _ ≤ (8*π^2*h^2)*(2*(F*(L/h*r)*(transferCost A M b (K*h^(2*n+3)) S*
        (F*(L/h*r)))/a^2)+2*(J/h*(C*h^(2*n+2)*r^2)*T)) := by
      gcongr <;> first | exact he.1 | exact hv
    _ = budget A M b K S F L a J C T * h^(2*n)*r^2*h^3 := by
      unfold budget transferCost
      rw [pow_add,pow_add]
      field_simp <;> ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hh.le hu)

theorem trace_gain (P : Physics Y G D S k₀ A d) (H : Band χ «ω» a b T)
    (X : Exit m χ «ω» S T) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hs : 4 ≤ S) (hb : Pure B) (hl : Localization m χ T S B) (n : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ w : Weights (m h), ∀ E ∈ Icc (a^2) (b^2), χ E = 1 →
      ∀ g : Signal, Inside 3 g →
        ‖traceRow (D.V (m h) (Real.sqrt E/h)) (w.T (defectTest S h B g))‖ ≤ Z*h^n*‖g‖ := by
  obtain ⟨f,hf⟩ := P.asymptotic
  obtain ⟨M,F,hM,hF,hw⟩ := weight_uniform hm
  obtain ⟨L,hL,hl'⟩ := defect_bound hb S
  obtain ⟨C,hC,hc⟩ := defect_small H.profile hs hb hl (2*n+2)
  have hw' : ContDiff ℝ 1 «ω» := H.smooth.of_le (by simp)
  obtain ⟨K,hK,hr⟩ := actual_return P.classical P.divergence hf X.cone P.radius X.outside
    X.high H.pos b H.length hw' X.late X.pure X.action X.decay H.profile P.lower hF (2*n)
  obtain ⟨J,hj⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_bound_of_continuousOn
    H.smooth.continuous.continuousOn
  have hω (t : ℝ) (ht : t ∈ Icc 0 T) : |«ω» t| ≤ J := hj t ht
  have hJ := (abs_nonneg _).trans (hω 0 ⟨le_rfl,H.length⟩)
  have hsml : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀*h < a :=
    (show Continuous (fun s : ℝ => k₀*s) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show k₀*(0:ℝ) < a by simpa using H.pos))
  let R := budget A M b K S F L a J C T
  refine ⟨Real.sqrt R,Real.sqrt_nonneg _,?_⟩
  filter_upwards [hg,hw,hc,hr,hsml,self_mem_nhdsWithin,P1S4Resolvent.resolves hm,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with s hs' hw₁ hc' hr' ha' hh hj' hu w E he hχ g hg'
  have hp : 0 < s := hh
  have hu' : s ≤ 1 := le_of_lt hu
  have hn (x : Plane) := P.lower.trans_le (hs'.1.2.1 x)
  obtain ⟨Ω,meas,hq⟩ := realise P.spectral w hn s
  letI := meas
  obtain ⟨μ,Φ,p,_,onto,hp₁,hp₀,rep⟩ := hq
  obtain ⟨U,Q,ev,hQ,hop⟩ := spectral_window_exists w hn onto hp₁ hp₀ rep
    H.profile.smooth.continuous H.profile.compact H.profile.positive
  let v := defectTest S s B g
  have hv : Inside S v := defect_inside hs hg'
  have hret := hr' hs'.1 w (hw₁.2.2 w) onto hp₁ rep ev hQ
  have hpair := signal_jump P.classical P.lap P.cuts P.bounded P.lower hs'.1 hs'.2 hw₁.1
    H.pos H.order hp hu' ((le_div_iff₀ hp).mpr ha'.le) P.radius w onto hp₁ rep ev hQ
    H.profile hw' H.unit H.length H.stop (by positivity) hret E he hv hv
  have ht : Continuous (fun t => U t (Q v)) := by
    have hv' : Continuous (P1S4Resolvent.operator m χ s) := time_cont H.profile hp _ hj'.2
    simpa only [← hop,comp_apply] using hv'.clm_apply (continuous_const (y:=v))
  have hhalf := small_half (E:=E) hp H.length ht hop H.smooth.continuous hω (hc' g hg')
  have hb' := (w.T.le_opNorm v).trans (mul_le_mul (hw₁.2.2 w)
    (hl' s ⟨hp,hu'⟩ g hg') (norm_nonneg _) hF)
  have hsp := expense (S := S) H.pos H.order P.bounded.nonneg hM hF hK hL.le hC hJ H.length
    hp hu' he n (norm_nonneg _) hb' (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine ((diagonal_residual hp _ _ hχ hpair hhalf).trans hsp).trans ?_
  rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm n 2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show R ≤ (Real.sqrt R)^2 by
      rcases le_total 0 R with hR|hR
      · exact (Real.sq_sqrt hR).ge
      · exact hR.trans (sq_nonneg _)) (by positivity)) (sq_nonneg _)
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
