import HourDArrival

/-! The smoothed media entering the terminal propagation step are
the signed regularizations used in the row replacement proof. An
arbitrary sequence at scales tending to zero has an unregularized
C¹ limit. There is no assumption on nontrapping at positive scales. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane Medium)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.WaveWindow.Control (LimitCompact TendsOnThree)
open Helmholtz.Paper.SmoothRows (smoothAt rho)
open Helmholtz.Paper.SmoothFamily (signed_converges mollify_zero)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (FirstBound mollify mollify_exterior)
namespace Helmholtz.HourD.Flight

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
    {A : Set Medium} {a b D L : ℝ} {Z : Set (Plane → ℝ)}

def regularized (μ : Measure Plane) (Z : Set (Plane → ℝ)) : ClassAt :=
  fun h => (fun n => smoothAt μ n h) '' Z

theorem small_radius {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0)) :
    Tendsto (fun i => s i ^rho) atTop (𝓝 0) := by
  have hr : 0 < rho := by norm_num [rho]
  have ht := ((Real.continuous_rpow_const hr.le).tendsto (0:ℝ)).comp
    (tendsto_nhdsWithin_iff.mp hs).1
  simpa only [Function.comp_def,Real.zero_rpow hr.ne'] using ht

theorem regularized_compact (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hc : LimitCompact Z Z)
    (hd : ∀ n ∈ Z, FirstBound n D ∧ flatOutside n 1)
    (hb : ∀ n ∈ Z, ∃ C, Bounds n C)
    (hn : ∀ n ∈ Z, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping n) :
    compactEscape (regularized μ Z) := by
  intro s hs g hg
  have hx (i : ℕ) : ∃ n ∈ Z, smoothAt μ n (s i) = g i := hg i
  choose f hf he using hx
  obtain ⟨φ,hφ,m,hm,hf'⟩ := hc f hf
  obtain ⟨C,hC⟩ := hb m hm
  have hφ' := hs.comp hφ.tendsto_atTop
  have ht := small_radius hφ'
  have hconv := signed_converges (f := f ∘ φ) (fun i => hd _ (hf _)) (hd m hm) hf' μ ht
  rw [mollify_zero] at hconv
  refine ⟨φ,m,C,hφ,?_,hC,(hd _ hm).1.cd,hn _ hm⟩
  intro ε hε
  filter_upwards [hconv ε hε,(tendsto_nhdsWithin_iff.mp hφ').2,
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi hs' ht'
  intro x
  rw [Function.comp_apply,← he]
  rcases le_or_gt ‖x‖ 3 with h|h
  · exact hi x h
  have hh : 0 < s (φ i) := hs'
  have hr : s (φ i)^rho < 1/2 := ht'
  have hflat : flatOutside (smoothAt μ (f (φ i)) (s (φ i))) (3/2) :=
    fun y hy => mollify_exterior hμ (Real.rpow_nonneg hh.le _) (hd _ (hf _)).2 (by linarith)
  have h₁ : 3/2 < ‖x‖ := by linarith
  have h₂ : 1 < ‖x‖ := by linarith
  simp [hflat x h₁,hflat.deriv h₁,(hd _ hm).2 x h₂,(hd _ hm).2.deriv h₂,hε.le]

theorem limits_escape (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (ha : 0 < a) (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b) (hL : 0 ≤ L)
    (hd : ∀ u ∈ A, ContDiff ℝ 1 u.n)
    (hh : ∀ u ∈ A, ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ L*‖x-y‖^(1/4:ℝ))
    (he : Escapes A) : compactEscape (regularized μ (limits A a b)) := by
  have hc := limits_closed (compact_limits ha hb hL hd hh)
  have hfirst := fun n (hn : n ∈ limits A a b) => (limits_first ha hL hh hn).1
  apply regularized_compact hμ hc hfirst
  · intro n hn
    have hg := (hfirst n hn).1.grad
    refine ⟨max (max 1 b) (max (1/a) (jetCap b L)),⟨
      (le_max_left _ _).trans (le_max_left _ _),
      fun x => ha.trans_le (hn.2.1 x).1,fun x =>
        (hn.2.1 x).2.trans ((le_max_right _ _).trans (le_max_left _ _)),fun x =>
        (one_div_le_one_div_of_le ha (hn.2.1 x).1).trans
          ((le_max_left _ _).trans (le_max_right _ _)),fun x =>
        (hg x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · exact fun n hn => he n hn.1 hn.2.2

theorem smoothing_bounds {m : ℝ → Plane → ℝ} (hm : Smoothing m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Bounds (m h) C ∧ ContDiff ℝ 1 (m h) := by
  obtain ⟨a,b,ha,hb,he⟩ := hm.1
  obtain ⟨D,hD,hg⟩ := hm.2.2 1 le_rfl
  refine ⟨max (max 1 b) (max (1/a) D),by positivity,?_⟩
  filter_upwards [he,hg] with h hh hj
  refine ⟨⟨(le_max_left _ _).trans (le_max_left _ _),
    fun x => ha.trans_le (hh.2 x).1,fun x =>
      (hh.2 x).2.trans ((le_max_right _ _).trans (le_max_left _ _)),fun x =>
      (one_div_le_one_div_of_le ha (hh.2 x).1).trans
        ((le_max_left _ _).trans (le_max_right _ _)),?_⟩,hh.1.of_le (by simp)⟩
  intro x
  have he' := hj x
  rw [norm_iteratedFDeriv_one,Nat.cast_one,sub_self,mul_zero,Real.rpow_zero,mul_one] at he'
  exact he'.trans ((le_max_right _ _).trans (le_max_right _ _))

#print axioms regularized_compact
#print axioms limits_escape
#print axioms smoothing_bounds
end Helmholtz.HourD.Flight
end
