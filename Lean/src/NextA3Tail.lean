import NextA3Cells
import HourSharedClock

/-! Uniformly rapid away from the closed escape relation. The exponent
in the statement is real, as required for the graph iteration. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter
open scoped Real Topology ContDiff InnerProduct
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.Nontrapping.EscapeGraph (integralRep)
open Helmholtz.P1S4Actual (Pure near physical integralOp two)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.WFA3 (Pieces row_sum)
open LongChain (Op)

open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.WFA3 (Pieces)

variable {b b' e e' : Symbol} {h ρ d s γ T τ : ℝ} {l : Plane → ℝ}
  {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {w f : Fn} {Z : Set Phase} {z p q : Phase}

structure Time («ω» α : ℝ → ℝ) (τ T : ℝ) : Prop where
  clock : TimeGap.Clock «ω» T
  smooth : ContDiff ℝ 1 α
  flat : ∀ t, |t| < τ → α t = 1

theorem Time.smooth_weight (a : Time «ω» α τ T) : ContDiff ℝ 1 (longWeight «ω» α) :=
  (contDiff_const.sub a.smooth).mul ((a.clock.smooth.of_le (by simp)).pow 2)

theorem Time.ends (a : Time «ω» α τ T) (t : ℝ) (ht : longWeight «ω» α t ≠ 0) : |t| ≤ T := by
  by_contra! h
  exact ht (by simp [longWeight,a.clock.stop t h.le])

theorem Time.bound (a : Time «ω» α τ T) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc (-T) T, |longWeight «ω» α t| ≤ D := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=-T) (b:=T)).exists_bound_of_continuousOn
    a.smooth_weight.continuous.continuousOn
  exact ⟨|D|+1,by positivity,fun t ht => by
    simpa [Real.norm_eq_abs] using (hD t ht).trans (show D ≤ |D|+1 by linarith [le_abs_self D])⟩

/-- The aperture and time are fixed before either family of wide slots. -/
structure Stage (w f : Fn) (Z : Set Phase) (ρ τ T d γ s : ℝ) (m n : ℝ → Plane → ℝ)
    (χ «ω» α : ℝ → ℝ) (b b' : Symbol) (z : Phase) : Prop where
  calcRule : Calculus
  first : Nonempty (Motion m)
  second : Nonempty (Motion n)
  close : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w d ∧ C1Close (n h) w d
  profile : Profile χ
  time : Time «ω» α τ T
  win : Window w f Z ρ τ T d γ s
  center : z ∈ Z
  spatial : ‖z.1‖ ≤ ρ
  left : Pure b
  right : Pure b'
  inside : Inside ρ b
  start : near b z s
  start' : near b' z s

variable (S : Stage w f Z ρ τ T d γ s m n χ «ω» α b b' z)
include S

theorem Stage.dropped (he : Pure e) (he' : Pure e') (heρ : Inside ρ e)
    (heρ' : Inside ρ e') (hp : near e p s) (hq : near e' q s)
    (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ¬ Active f d γ b e e' → ∀ x y,
      ‖partK m n b b' e e' χ (longWeight «ω» α) T h x y‖ ≤ C*h^(N+1) := by
  obtain ⟨M⟩ := S.first
  obtain ⟨M'⟩ := S.second
  obtain ⟨_,_,_,_,hu⟩ := M.smooth.1
  obtain ⟨_,_,_,_,hv⟩ := M'.smooth.1
  obtain ⟨C,hC,hk⟩ := discard_product (τ:=τ) S.calcRule M M' S.time.clock.length
    S.win.small (le_refl (2*s)) S.left S.right he he' S.start S.start' hp hq S.profile N
  obtain ⟨D,hD,hW⟩ := S.time.bound
  let A := (volume (Icc (-T) T)).toReal * (D*C/(2*π))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hu,hv,S.close,hk,mixed_joint M.smooth S.left he S.profile,
    mixed_joint M'.smooth S.right he' S.profile] with h hh hl hr hc hkh h₁ h₂ hno x y
  have hpos : 0 < h := hh
  have hn : ¬ Keeps (m h) (n h) (2*s) τ T b b' e e' := by
    intro hk'
    exact hno (S.win.active S.center S.spatial S.start S.start' hp hq S.inside heρ heρ'
      hc.1 hc.2 (hl.1.of_le (by simp)) (hr.1.of_le (by simp)) hk')
  exact (discard_integral hpos hC hD N S.time.clock.smooth.continuous S.time.smooth.continuous
    S.time.flat hW h₁ h₂ (hkh hn) x y).trans
      (mul_le_mul_of_nonneg_right (show A ≤ A + 1 by linarith) (by positivity))

theorem Stage.cell_tail (he : Pure e) (he' : Pure e') (heρ : Inside ρ e)
    (heρ' : Inside ρ e') (hp : near e p s) (hq : near e' q s) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, f y < f x + 2*γ →
      ‖partK m n b b' e e' χ (longWeight «ω» α) T h x y‖ ≤ C*h^(N+1) := by
  obtain ⟨C,hC,hk⟩ := S.dropped he he' heρ heρ' hp hq N
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,hk] with h hh hn x y hxy
  have hpos : 0 < h := hh
  by_cases ha : Active f d γ b e e'
  · have hzero : x ∉ footprint b ∨ y ∉ footprint e := by
      by_contra! h
      exact hxy.not_ge (ha.rises x h.1 y h.2)
    rw [part_zero hpos S.left he hzero]
    simp only [norm_zero]
    positivity
  exact hn ha x y

theorem Stage.tail (he : Pure e) (he' : Pure e') (heρ : Inside ρ e)
    (heρ' : Inside ρ e') (M : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, f y < f x + 2*γ →
      ‖partK m n b b' e e' χ (longWeight «ω» α) T h x y‖ ≤ h^M := by
  obtain ⟨E,hE⟩ := cells he heρ S.win.small
  obtain ⟨F,hF⟩ := cells he' heρ' S.win.small
  obtain ⟨N,hN⟩ := exists_nat_gt M
  choose C hC hk using fun ij : Fin E.size × Fin F.size =>
    S.cell_tail (E.pure ij.1) (F.pure ij.2) (hE ij.1) (hF ij.2)
      (E.close ij.1) (F.close ij.2) N
  let D := ∑ ij, C ij
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => (hC i).le)
  obtain ⟨m₀⟩ := S.first
  obtain ⟨n₀⟩ := S.second
  have hsum := part_sum m₀.smooth n₀.smooth S.profile S.left S.right he he'
    E F S.time.smooth_weight.continuous T
  have hd : 0 < (D+1)⁻¹ := by positivity
  filter_upwards [self_mem_nhdsWithin,hsum,eventually_all.mpr hk,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with h hh hs hu hc hv x y hxy
  have hpos : 0 < h := hh
  have h1 : h < 1 := hv
  have h2 : h < (D+1)⁻¹ := hc
  have h3 : D*h ≤ 1 := by
    rw [← one_div,lt_div_iff₀ (by positivity)] at h2
    nlinarith
  rw [hs x y]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun ij _ => hu ij x y hxy)).trans ?_)
  rw [← Finset.sum_mul,pow_succ,mul_left_comm]
  change h^N * (D*h) ≤ h^M
  refine (mul_le_of_le_one_right (by positivity) h3).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hpos h1.le hN.le

omit S in
def RapidAt (f : Plane → ℝ) (ρ γ M h : ℝ) (A : Op) : Prop :=
  ∃ K : Plane → Plane → ℂ, integralRep A K ∧ Measurable (Function.uncurry K) ∧
    (∀ x y, ρ < ‖x‖ ∨ ρ < ‖y‖ → K x y = 0) ∧
    ∀ x y, f y < f x + 2*γ → ‖K x y‖ ≤ h^M

theorem Stage.rapid (he : Pure e) (he' : Pure e') (hl : ContDiff ℝ ∞ l)
    (hs : ∀ x, ρ ≤ ‖x‖ → l x = 0) (M : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), RapidAt f ρ γ M h (lateOp m n b b' e e' χ «ω» α l h) := by
  obtain ⟨m₀⟩ := S.first
  obtain ⟨n₀⟩ := S.second
  have hb := trim_pure hl he
  have hb' := trim_pure hl he'
  have hxy := trim_inside hs e
  have hxy' := trim_inside hs e'
  filter_upwards [self_mem_nhdsWithin,S.tail hb hb' hxy hxy' M,
    short_action m₀.smooth n₀.smooth S.profile S.left S.right hb hb' S.time.smooth_weight
      S.time.ends,mixed_joint m₀.smooth S.left hb S.profile,
    mixed_joint n₀.smooth S.right hb' S.profile] with h hh ht ha hw hv
  refine ⟨partK m n b b' (trim l e) (trim l e') χ (longWeight «ω» α) T h,
    ha,piece_measurable h T S.time.smooth_weight.continuous hw hv,?_,ht⟩
  intro x y hxy'
  apply part_zero hh S.left hb
  exact hxy'.imp (fun hx hx' => hx.not_ge (S.inside x hx'))
    (fun hy hy' => hy.not_ge (hxy y hy'))

end Helmholtz.Nontrapping.ShellGain.Late
end
