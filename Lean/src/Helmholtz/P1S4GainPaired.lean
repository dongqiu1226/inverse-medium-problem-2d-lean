import Helmholtz.P1S4GainWeight
import Helmholtz.P1S4Moment
import Helmholtz.P1S4MiddleError

/-! Lemma 4.4, C. Recover the propagated row with any real
compact momentum cutoff at its input from the unrestricted
single-factor estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short Helmholtz.P1S4Profile
namespace Helmholtz.P1S4Actual

variable {m : ℝ → Plane → ℝ} {b e : Symbol} {χ : ℝ → ℝ}

theorem paired_bound (m : ℝ → Plane → ℝ) (hb : Pure b) (he : Pure e) (H : Profile χ) :
    bounded (paired m b e χ id) := by
  obtain ⟨B,hB,h₁⟩ := physical_bound (m:=m) hb he H
  refine ⟨B,hB,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh x y t
  have hp : 0 < h := hh
  change ‖(h:ℂ)^2 * physical m b e χ h (h*tau t) (x,y)‖ ≤ B
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left (h₁ h hp _ _) (sq_nonneg h)).trans_eq (by field_simp)

theorem Gain.paired (hm : Smoothing m) (hb : Pure b) (he : Pure e) (H : Profile χ)
    (hk : Gain m b (core m b χ)) : Gain m b (P1S4Actual.paired m b e χ id) := by
  intro R hR ε hε N
  obtain ⟨hf,hu,_⟩ := core_freezing hm H hb
  obtain ⟨C,hC,h₁⟩ := hk.shift hu hR hε N
  obtain ⟨D,hD,h₂⟩ := he.moment_mass N
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,hf,h₁,paired_integral hm H hb e id] with
    h hh hu h₃ h₄ x y t hr hs
  have hp := weight_pos hh x y (h*tau t)
  let W := weight h x y (h*tau t)^N
  have hw : 0 ≤ W := pow_nonneg hp.le _
  let F := fun z => core m b χ h x z t * fixedRow e h y z
  have hi : Integrable F := (hu.2 x t _).1
  obtain ⟨hj,hj'⟩ := h₂ h hh y
  rw [h₄,id_eq]
  change W * ‖∫ z, F z‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hw).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj' hC.le)
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono (hi.norm.const_mul W) (hj.const_mul C)
  intro z
  dsimp only [F,W,moment]
  rw [norm_mul,← mul_assoc,← mul_assoc C]
  exact mul_le_mul_of_nonneg_right (h₃ _ _ _ hr hs z) (norm_nonneg _)

#print axioms paired_bound
#print axioms Gain.paired
end Helmholtz.P1S4Actual
end
