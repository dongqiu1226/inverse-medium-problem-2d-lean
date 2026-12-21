import Helmholtz.P1S4MaskSwap
import Helmholtz.P1S4SliceError

/-! Lemma 4.7, C. Insert a Fourier multiplier with
smooth plateau after an arbitrary physical compact cutoff. The
remainder is uniform in the entire unit ball of physical L². -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mask
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {β : 𝓢(Plane,ℂ)} {δ : ℝ}

theorem insert (hb : Pure b) (hg : Plateau b β δ) (hd : 0 < δ) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h > 0, ∀ (f : State) (x : Plane),
      ‖output (mask β h) (series (lift b) h f) x - series (lift b) h f x‖ ≤
        D*h^N*‖f‖ := by
  obtain ⟨A,R,h₁⟩ := budget hb.smooth hb.compact
  obtain ⟨D,hD,h₂⟩ := slice_error hb hg hd (N+1)
  have hr := h₁.radius
  have hu := P1S4Mean.unit_pos
  refine ⟨D*R*Real.sqrt P1S4Mean.unitArea,by positivity,?_⟩
  intro h hh f x
  obtain ⟨hi,he⟩ := output_swap h₁ hh β f x
  rw [he,series,← integral_sub hi (h₁.integrable hh f x)]
  let F := fun ξ => output (mask β h) (carrier b h ξ) x * (𝓕 f : State) ξ -
    carrier b h ξ x * (𝓕 f : State) ξ
  change ‖∫ ξ, F ξ‖ ≤ _
  have hz (ξ) (hξ : ξ ∉ closedBall (0:Plane) (R/h)) : F ξ = 0 := by
    have hg' : carrier b h ξ = 0 := funext fun y => h₁.vanish hh y ξ hξ
    simp [F,hg',output]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have ht := ((Lp.memLp (𝓕 f : State)).norm.locallyIntegrable (by norm_num))
    |>.integrableOn_isCompact (isCompact_closedBall 0 (R/h))
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
    (ht.const_mul (D*h^(N+1))) ?_).trans ?_
  · filter_upwards with ξ
    unfold F
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (h₂ h hh ξ x) (norm_nonneg _)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (cut_mass f (div_pos hr hh))
    (by positivity : 0 ≤ D*h^(N+1))).trans_eq (by rw [pow_succ]; field_simp)

#print axioms insert
end Helmholtz.P1S4Actual
end
