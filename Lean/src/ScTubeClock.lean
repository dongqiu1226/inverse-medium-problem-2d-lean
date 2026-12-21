import ScFlatPhase

/-!
Lemma 4.2, lines 858–868. A time extension with a
strictly positive denominator on its closed support.
The construction keeps the whole interval [0,d], even
when the actual step length varies continuously.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Metric


variable {d r ε t : ℝ} {b : ℝ → ℝ}

structure ClockPlateau (d r : ℝ) (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  one : ∀ t ∈ Icc (0:ℝ) d, b t = 1
  support : tsupport b ⊆ Icc (-(r/12)) (d+r/12)

theorem clock_plateau (hd : 0 < d) (hr : 0 < r) :
    ∃ b, ClockPlateau d r b := by
  let χ : ContDiffBump (d/2) := ⟨d/2,d/2+r/12,by positivity,by linarith⟩
  refine ⟨χ,χ.contDiff,?_,?_⟩
  · intro t ht
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall,Real.dist_eq,abs_le]
    change -(d/2) ≤ t-d/2 ∧ t-d/2 ≤ d/2
    constructor <;> linarith [ht.1,ht.2]
  intro t ht
  rw [χ.tsupport_eq,mem_closedBall,Real.dist_eq,abs_le] at ht
  change -(d/2+r/12) ≤ t-d/2 ∧ t-d/2 ≤ d/2+r/12 at ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem clock_ratio_positive (hr : 0 < r) (he : ε ∈ Icc (0:ℝ) 1)
    (hb : ClockPlateau d r b) (ht : t ∈ tsupport b) :
    0 < r+3*ε*t := by
  have h₁ := (hb.support ht).1
  nlinarith [mul_le_mul_of_nonneg_left h₁ he.1,
    mul_le_mul_of_nonneg_right he.2 hr.le]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {θ : ℝ} {a : ℝ → ℝ}

def rotatingClock (L : Phase ≃L[ℝ] H) (b a : ℝ → ℝ) (r ε : ℝ)
    (z v : H) (t : ℝ) (p : Phase) :=
  b t * a (‖embedPhase L p - z + t • v‖^2 / (r+3*ε*t)^2)

theorem clock_matches (L : Phase ≃L[ℝ] H) (z v : H)
    (hb : ClockPlateau d r b) {T s : ℝ} (ht : T ≤ d) (hs : s ∈ Icc 0 T)
    (a : ℝ → ℝ) (ε : ℝ) :
    rotatingClock L b a r ε z v (T-s) = fun p ↦ moving a r ε T z v s (embedPhase L p) := by
  funext p
  have h : T-s ∈ Icc (0:ℝ) d := ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩
  rw [rotatingClock,hb.one _ h,one_mul,moving,tubeRatio,tubeOffset,tubeRadius,
    show s-T = -(T-s) from (neg_sub T s).symm,neg_smul,sub_neg_eq_add]

theorem clock_smooth (L : Phase ≃L[ℝ] H) (z v : H)
    (hr : 0 < r) (he : ε ∈ Icc (0:ℝ) 1)
    (ha : TubeCutoff θ a) (hb : ClockPlateau d r b) :
    ContDiff ℝ ∞ (Function.uncurry (rotatingClock L b a r ε z v)) := by
  let X := fun q : ℝ × Phase ↦ embedPhase L q.2 - z + q.1 • v
  let R := fun q : ℝ × Phase ↦ r+3*ε*q.1
  have hX : ContDiff ℝ ∞ X := by unfold X; fun_prop
  have hX' : ContDiff ℝ ∞ (fun q ↦ ‖X q‖^2) := by
    exact hX.norm_sq ℝ
  have hR : ContDiff ℝ ∞ R := by unfold R; fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases ht : q.1 ∈ tsupport b
  · have hp : R q ≠ 0 := (clock_ratio_positive hr he hb ht).ne'
    exact (hb.smooth.comp contDiff_fst).contDiffAt.mul
      (ha.regular.contDiffAt.comp q
        (hX'.contDiffAt.div (hR.pow 2).contDiffAt (pow_ne_zero _ hp)))
  have h₀ : Function.uncurry (rotatingClock L b a r ε z v) =ᶠ[𝓝 q] (fun _ ↦ 0) := by
    filter_upwards [(continuous_fst.tendsto q).eventually
      (isClosed_closure.isOpen_compl.mem_nhds (show q.1 ∈ (tsupport b)ᶜ from ht))]
      with p hp
    have h : b p.1 = 0 := by
      by_contra hn
      exact hp (subset_closure hn)
    simp [Function.uncurry,rotatingClock,h]
  exact contDiffAt_const.congr_of_eventuallyEq h₀

#print axioms clock_plateau
#print axioms clock_ratio_positive
#print axioms clock_matches
#print axioms clock_smooth

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
