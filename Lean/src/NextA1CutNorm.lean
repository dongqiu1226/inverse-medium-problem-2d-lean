import NextA1Swap

/-!
The cost of the two integrations in the short product is h⁻³. The
tested estimate holds uniformly in the output point. Outside the
output footprint both rows vanish, so the resulting L² bound uses
only the fixed area of the observation disk.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open LongChain (Op)

open Set MeasureTheory Filter
open scoped Topology Real
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball volumeFactor)
open Helmholtz.P1S4Actual (ContinuousThree SupportedAt integral_action integralOp)
open Helmholtz.P1ShortJoin (Term integrated)
open Helmholtz.P1S4Short (cut)

variable {h D S : ℝ} {ω : ℝ → ℂ} {u v U V : Term} {k : ℕ}

theorem tested_row_integrable (hu : ContinuousThree (u h)) (hv : ContinuousThree (v h))
    (hs : SupportedAt u h) (x : Plane) (f : Signal) (t : ℝ) :
    Integrable (fun y => u h x y t * v h x y t * f y) := by
  obtain ⟨K,hK,hk⟩ := hs
  have hc : Continuous (fun y => u h x y t * v h x y t) := (hu.row x t).mul (hv.row x t)
  have hsup : HasCompactSupport (fun y => u h x y t * v h x y t) := by
    refine HasCompactSupport.intro (hK.image continuous_snd) ?_
    intro y hy
    have hn : (x,y) ∉ K := fun hxy => hy ⟨(x,y),hxy,rfl⟩
    rw [hk (x,y) hn,zero_mul]
  exact (hc.memLp_of_hasCompactSupport (p:=2) (μ:=volume) hsup).integrable_mul (Lp.memLp f)

def timeMass (ω : ℝ → ℂ) := ∫ t, ‖ω t‖

theorem timeMass.nonneg (ω : ℝ → ℂ) : 0 ≤ timeMass ω :=
  integral_nonneg (fun t => norm_nonneg _)

theorem integrated_loss (hh : 0 < h) (hd : 0 ≤ D)
    (hu : ContinuousThree (u h)) (hv : ContinuousThree (v h)) (hs : SupportedAt u h)
    (hu' : ContinuousThree (U h)) (hv' : ContinuousThree (V h)) (hs' : SupportedAt U h)
    (hc : Continuous ω) (hk : HasCompactSupport ω)
    (ht : ∀ t, ω (h*t) ≠ 0 → ∀ x, Tested (fun y =>
      u h x y t * v h x y t - U h x y t * V h x y t) (D*h^(k+3)))
    (x : Plane) (f : Signal) :
    ‖(∫ y, integrated (Helmholtz.P1S4Short.cut ω u v) h (x,y) * f y) -
      (∫ y, integrated (Helmholtz.P1S4Short.cut ω U V) h (x,y) * f y)‖ ≤ timeMass ω*D*h^k*‖f‖ := by
  obtain ⟨hi,he⟩ := cut_swap hh hu hv hs hc hk x f
  obtain ⟨hi',he'⟩ := cut_swap hh hu' hv' hs' hc hk x f
  rw [he,he',← mul_sub,← integral_sub hi hi']
  simp_rw [← mul_sub]
  rw [show timeMass ω*D*h^k*‖f‖ = timeMass ω*(D*‖f‖)*h^k by ring]
  apply time_loss hh (mul_nonneg hd (norm_nonneg _)) hc hk k
  intro t ht'
  rw [← integral_sub (tested_row_integrable hu hv hs x f t)
    (tested_row_integrable hu' hv' hs' x f t)]
  simp_rw [← sub_mul]
  exact ((ht t ht' x f).2).trans_eq (by ring)

theorem disk_bound {A : Op} (hd : 0 ≤ D)
    (h : ∀ f : Signal, ∀ᵐ x : Plane,
      ‖A f x‖ ≤ D*‖f‖ ∧ (x ∉ ball S → A f x = 0)) :
    ‖A‖ ≤ D*volumeFactor S := by
  have hv : 0 ≤ volumeFactor S := norm_nonneg _
  refine A.opNorm_le_bound (mul_nonneg hd hv) ?_
  intro f
  have he : A f = restrictDisk S (A f) := by
    apply Lp.ext
    filter_upwards [h f,restrictDisk_ae S (A f)] with x hx hy
    by_cases hm : x ∈ ball S
    · rw [hy,indicator_of_mem hm]
    rw [hy,indicator_of_notMem hm,hx.2 hm]
  rw [he,mul_right_comm]
  exact disk_cap (mul_nonneg hd (norm_nonneg f)) ((h f).mono fun _ hx _ => hx.1)

theorem cut_norm (hh : 0 < h) (hd : 0 ≤ D)
    (hu : ContinuousThree (u h)) (hv : ContinuousThree (v h)) (hs : SupportedAt u h)
    (hu' : ContinuousThree (U h)) (hv' : ContinuousThree (V h)) (hs' : SupportedAt U h)
    (hc : Continuous ω) (hk : HasCompactSupport ω)
    (ht : ∀ t, ω (h*t) ≠ 0 → ∀ x, Tested (fun y =>
      u h x y t * v h x y t - U h x y t * V h x y t) (D*h^(k+3)))
    (hz : ∀ x ∉ ball S, ∀ y t, u h x y t = 0 ∧ U h x y t = 0) :
    ‖integralOp (Helmholtz.P1S4Short.cut ω u v) h - integralOp (Helmholtz.P1S4Short.cut ω U V) h‖ ≤
      timeMass ω*D*volumeFactor S*h^k := by
  have hω := timeMass.nonneg ω
  rw [mul_right_comm (timeMass ω*D)]
  refine disk_bound (by positivity) ?_
  intro f
  filter_upwards [integral_action hh hu hv hc hk hs f,integral_action hh hu' hv' hc hk hs' f,
    Lp.coeFn_sub (integralOp (Helmholtz.P1S4Short.cut ω u v) h f) (integralOp (Helmholtz.P1S4Short.cut ω U V) h f)] with x hx hy he
  rw [ContinuousLinearMap.sub_apply,he,Pi.sub_apply,hx.2,hy.2]
  refine ⟨integrated_loss hh hd hu hv hs hu' hv' hs' hc hk ht x f,?_⟩
  intro hn
  simp [integrated,Helmholtz.P1S4Short.cut,fun y t => (hz x hn y t).1,fun y t => (hz x hn y t).2]

end Helmholtz.Nontrapping.ShellGain.Early
end
