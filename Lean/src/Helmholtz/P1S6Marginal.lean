import Helmholtz.P1S6Patch

/-! Section 6. Differentiation and smoothness of the actual integral over a strip coordinate. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def marginal (w : ℝ × ℝ → ℂ) (x : ℝ) := ∫ y, w (x,y)

variable {w : ℝ × ℝ → ℂ}

theorem Patch.dom (hw : Patch w) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ x y, ‖w (x,y)‖ ≤ b y := by
  have hc : IsCompact (tsupport w) := hw.compact
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hw.smooth.continuous.continuousOn
  let S := Prod.snd '' tsupport w
  have hs : IsCompact S := hc.image continuous_snd
  refine ⟨S.indicator (fun _ => |C|),
    (integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.measurableSet,fun x y => ?_⟩
  by_cases hz : w (x,y) = 0
  · rw [hz,norm_zero]
    exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hmem : (x,y) ∈ tsupport w := subset_tsupport _ hz
  rw [indicator_of_mem (show y ∈ S from ⟨(x,y),hmem,rfl⟩)]
  exact (hC _ hmem).trans (le_abs_self _)

theorem Patch.marginal_hasDerivAt (hw : Patch w) (x : ℝ) :
    HasDerivAt (marginal w) (marginal (dx w) x) x := by
  obtain ⟨b,hb,h⟩ := hw.px.dom
  have hf := hw.lineY x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun s y => w (s,y))
    (F':=fun s y => dx w (s,y)) (μ:=volume) (x₀:=x) (s:=univ) univ_mem
    (Eventually.of_forall (fun s => (hw.lineY s).smooth.continuous.aestronglyMeasurable))
    (hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact)
    (hw.px.lineY x).smooth.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun y s _ => h s y)) hb ?_).2
  refine Eventually.of_forall (fun y s _ => ?_)
  have hd := ((hw.lineX y).smooth.differentiable (by simp) s).hasDerivAt
  rw [hw.derivX] at hd
  exact hd

theorem Patch.marginal_deriv (hw : Patch w) :
    deriv (marginal w) = marginal (dx w) :=
  funext fun x => (hw.marginal_hasDerivAt x).deriv

theorem Patch.marginal_test (hw : Patch w) : Test (marginal w) := by
  constructor
  · rw [contDiff_infty]
    intro n
    induction n generalizing w with
    | zero =>
      have hd : Differentiable ℝ (marginal w) := fun x => (hw.marginal_hasDerivAt x).differentiableAt
      simpa using hd.continuous
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv, hw.marginal_deriv]
      exact ⟨fun x => (hw.marginal_hasDerivAt x).differentiableAt,by simp, ih hw.px⟩
  · apply HasCompactSupport.intro
      ((show IsCompact (tsupport w) from hw.compact).image continuous_fst)
    intro x hx
    have hz : ∀ y, w (x,y) = 0 := fun y => by
      by_contra hn
      exact hx ⟨(x,y),subset_tsupport _ hn,rfl⟩
    simp [marginal,hz]

#print axioms Patch.dom
#print axioms Patch.marginal_hasDerivAt
#print axioms Patch.marginal_deriv
#print axioms Patch.marginal_test
end Helmholtz.Instability.P1Strip
