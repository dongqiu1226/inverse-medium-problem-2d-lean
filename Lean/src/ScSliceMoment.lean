import ScThreeLegs
import ShellApplication

/-!
Lemmas 4.3 and 4.6, lines 795–796 and 957. Uniform
Fourier moments in the second variable of a compact phase
symbol. Constants are chosen before the base point x.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def symbolRow (a : Phase → ℂ) (x p : Plane) := a (x,p)
def symbolDiff (a : Phase → ℂ) (v : Plane) (z : Phase) :=
  fderiv ℝ a z ((0:Plane),v)

variable {a : Phase → ℂ}

theorem row_symbol_smooth (ha : ContDiff ℝ ∞ a) (x : Plane) :
    ContDiff ℝ ∞ (symbolRow a x) :=
  ha.comp (contDiff_const.prodMk contDiff_id)

theorem row_symbol_compact (hk : HasCompactSupport a) (x : Plane) :
    HasCompactSupport (symbolRow a x) := by
  have hc := (show IsCompact (tsupport a) from hk).image continuous_snd
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro p hp
  exact ⟨(x,p),subset_closure (show a (x,p) ≠ 0 from hp),rfl⟩

theorem symbol_diff_smooth (ha : ContDiff ℝ ∞ a) (v : Plane) :
    ContDiff ℝ ∞ (symbolDiff a v) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  exact hd.clm_apply contDiff_const

theorem symbol_diff_compact (hk : HasCompactSupport a) (v : Plane) :
    HasCompactSupport (symbolDiff a v) := by
  have hc : HasCompactSupport (fderiv ℝ a) := hk.fderiv (𝕜 := ℝ)
  refine (show IsCompact (tsupport (fderiv ℝ a)) from hc).of_isClosed_subset
    isClosed_closure (closure_mono ?_)
  intro z hz
  change fderiv ℝ a z ((0:Plane),v) ≠ 0 at hz
  exact fun h ↦ hz (by rw [show fderiv ℝ a z = 0 from h]; rfl)

theorem symbol_diff_row (ha : ContDiff ℝ ∞ a) (x v : Plane) :
    symbolRow (symbolDiff a v) x = directional v (symbolRow a x) := by
  funext p
  have hp : HasDerivAt (fun t : ℝ ↦ p+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have h : HasDerivAt (fun t : ℝ ↦ (x,p+t • v)) ((0:Plane),v) 0 :=
    (hasDerivAt_const (0:ℝ) x).prodMk hp
  have h₁ := ((ha.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have h₂ := along_direction (row_symbol_smooth ha x) p v 0
  have he := h₁.unique h₂
  simpa only [zero_smul,add_zero,symbolRow,symbolDiff] using he

theorem symbol_envelope (ha : Continuous a) (hk : HasCompactSupport a) :
    ∃ b : Plane → ℝ, Integrable b ∧ ∀ x p, ‖symbolRow a x p‖ ≤ b p := by
  classical
  have hc : IsCompact (tsupport a) := hk
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  let S := Prod.snd '' tsupport a
  have hs : IsCompact S := hc.image continuous_snd
  let b := S.indicator (fun _ ↦ max D 0)
  refine ⟨b,(integrable_indicator_iff hs.measurableSet).mpr
    (continuous_const.continuousOn.integrableOn_compact hs),?_⟩
  intro x p
  by_cases h : a (x,p) = 0
  · rw [symbolRow,h,norm_zero]
    by_cases hp : p ∈ S
    · simpa [b,hp] using (le_max_right D 0)
    simp [b,hp]
  have hz : (x,p) ∈ tsupport a := subset_closure h
  rw [show b p = max D 0 from indicator_of_mem (show p ∈ S from ⟨_,hz,rfl⟩) _]
  exact (hD _ hz).trans (le_max_left _ _)


theorem uniform_moment (n : ℕ) (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z, ‖z‖^n * ‖inverseIntegral (symbolRow a x) z‖ ≤ C := by
  classical
  induction n generalizing a with
  | zero =>
    obtain ⟨b,hb,h⟩ := symbol_envelope ha.continuous hk
    refine ⟨|∫ p, b p|+1,by positivity,?_⟩
    intro x z
    rw [pow_zero,one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul,phase_norm,one_mul]
    have hi : Integrable (symbolRow a x) volume := (row_symbol_smooth ha x).continuous.integrable_of_hasCompactSupport
      (row_symbol_compact hk x)
    exact (integral_mono hi.norm hb (h x)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  | succ n ih =>
    obtain ⟨s,hs⟩ := test_directions
    choose C hc hb using fun v ↦ ih (symbol_diff_smooth ha v) (symbol_diff_compact hk v)
    have hsum : 0 ≤ ∑ v ∈ s, C v := Finset.sum_nonneg fun v _ ↦ (hc v).le
    refine ⟨(∑ v ∈ s, C v)+1,by positivity,?_⟩
    intro x z
    by_cases hz : z = 0
    · simp only [hz,norm_zero,zero_pow (Nat.succ_ne_zero n),zero_mul]; positivity
    obtain ⟨v,hv,hproj⟩ := hs z hz
    calc
      _ = ‖z‖^n * (‖z‖ * ‖inverseIntegral (symbolRow a x) z‖) :=
        by rw [pow_succ,mul_assoc]
      _ ≤ ‖z‖^n * (‖phaseRate z v‖ * ‖inverseIntegral (symbolRow a x) z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hproj (norm_nonneg _))
          (by positivity)
      _ = ‖z‖^n * ‖inverseIntegral (symbolRow (symbolDiff a v) x) z‖ := by
        rw [symbol_diff_row ha,inverse_direction (row_symbol_smooth ha x)
          (row_symbol_compact hk x),norm_mul,norm_neg]
      _ ≤ C v := hb v x z
      _ ≤ _ := (Finset.single_le_sum (f := C) (fun i _ ↦ (hc i).le) hv).trans
        (le_add_of_nonneg_right zero_le_one)

#print axioms row_symbol_smooth
#print axioms row_symbol_compact
#print axioms symbol_diff_smooth
#print axioms symbol_diff_compact
#print axioms symbol_diff_row
#print axioms symbol_envelope
#print axioms uniform_moment

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
