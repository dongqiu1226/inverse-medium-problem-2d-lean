import ScProjectedLow

/-!
Lemma 4.7, lines 1172–1187, and Lemma 4.8, lines
1240–1244. A Fourier superposition with two negative
phases adds the momenta. The mixed-sign case uses the
same result with the input sign reversed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def incomingRow (p : Plane → ℂ) (y : Plane) :=
  ∫ ξ, conj (posPhase y ξ) * p ξ

variable {p q g : Plane → ℂ}

theorem character_negative (x ξ : Plane) : posPhase (-x) ξ = conj (posPhase x ξ) := by
  have h := phase_sub (0:Plane) x ξ
  rw [zero_sub,show posPhase 0 ξ = 1 by simp [posPhase],one_mul] at h
  exact h.symm

theorem character_add (x ξ η : Plane) :
    posPhase x (ξ+η) = posPhase x ξ * posPhase x η := by
  unfold posPhase
  rw [inner_add_right,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem row_inverse_negative (p : Plane → ℂ) (x : Plane) :
    incomingRow p x = inverseIntegral p (-x) := by
  simp only [incomingRow,inverseIntegral,character_negative]

theorem incoming_cont (hp : Integrable p) : Continuous (incomingRow p) := by
  have he : incomingRow p = fun x ↦ inverseIntegral p (-x) := funext (row_inverse_negative p)
  rw [he]
  exact (inverse_integrable_continuous hp).comp continuous_id.neg

theorem incoming_direct (p : Plane → ℂ) (x : Plane) :
    incomingRow p x = direct p x := by
  unfold incomingRow direct
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [posPhase,real_inner_comm ξ x]

theorem row_bound (hp : Integrable p) (x : Plane) :
    ‖incomingRow p x‖ ≤ ∫ ξ, ‖p ξ‖ := by
  unfold incomingRow
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul,Complex.norm_conj,phase_unit,one_mul]

theorem row_product_integrable (hg : Integrable g) (hp : Integrable p) :
    Integrable (fun y ↦ g y * incomingRow p y) := by
  refine (hg.norm.mul_const (∫ ξ, ‖p ξ‖)).mono'
    (hg.aestronglyMeasurable.mul (incoming_cont hp).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (row_bound hp y) (norm_nonneg _)


theorem row_direct (hp : Integrable p) (hg : Integrable g) (ξ : Plane) :
    direct (fun x ↦ g x*incomingRow p x) ξ = ∫ η, p η*direct g (ξ+η) := by
  let F := fun z : Plane × Plane ↦ conj (posPhase z.1 (ξ+z.2)) * (g z.1*p z.2)
  have hc : Continuous (fun z : Plane × Plane ↦ conj (posPhase z.1 (ξ+z.2))) := by
    unfold posPhase
    fun_prop
  have hi := hg.mul_prod hp
  have hf : Integrable F ((volume : Measure Plane).prod (volume : Measure Plane)) := by
    refine hi.norm.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [F,norm_mul,Complex.norm_conj,phase_unit,one_mul,le_refl]
  calc
    _ = ∫ x, ∫ η, F (x,η) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [F,incomingRow,character_add,map_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with η
      ring
    _ = ∫ η, ∫ x, F (x,η) := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with η
      rw [direct,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold F
      ring

theorem double_direct (hp : Integrable p) (hq : Integrable q) (hg : Integrable g) :
    (∫ y, g y*incomingRow p y*incomingRow q y) =
      ∫ η, q η * ∫ ξ, p ξ * direct g (η+ξ) := by
  have h := row_direct hq (row_product_integrable hg hp) 0
  have hz : ∀ x : Plane, conj (posPhase x 0) = 1 := by simp [posPhase]
  change (∫ x, conj (posPhase x 0)*(g x*incomingRow p x*incomingRow q x)) = _ at h
  simp only [hz,one_mul,zero_add,row_direct hp hg] at h
  exact h

theorem incoming_reflected (p : Plane → ℂ) (x : Plane) :
    inverseIntegral p x = incomingRow (fun ξ ↦ p (-ξ)) x := by
  rw [row_inverse_negative]
  unfold inverseIntegral
  rw [← integral_neg_eq_self (fun ξ ↦ posPhase x ξ * p ξ)]
  apply integral_congr_ae
  filter_upwards with ξ
  simp [posPhase,inner_neg_left,inner_neg_right]

#print axioms character_negative
#print axioms character_add
#print axioms row_inverse_negative
#print axioms incoming_cont
#print axioms incoming_direct
#print axioms row_bound
#print axioms row_product_integrable
#print axioms row_direct
#print axioms double_direct
#print axioms incoming_reflected

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
