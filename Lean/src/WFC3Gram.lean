import WFC3Weight
import WFC3Compress

/-! TeX 2192–2199. Sobolev pairing of two vertical scales. Eight
powers of joint decay cover the five powers of the Sobolev weight
and leave an integrable three powers on the plane. -/
noncomputable section
open Filter MeasureTheory Set Helmholtz.Data
open scoped Real FourierTransform
namespace Helmholtz.Instability.Strip

def verticalDecay (D v : ℝ) (f : Plane → ℂ) : Prop :=
  ∀ ξ : Plane, (1+‖compress v ξ‖)^8 * ‖𝓕 f ξ‖ ≤ v^3 * D

def gramFactor (D : ℝ) := (1+2*π)^5 * D^2

def gramMajorant (D u v : ℝ) (ξ : Plane) :=
  gramFactor D * (v/u)^3 * (u * sheetTail (compress u ξ))

theorem gramMajorant_integrable (D : ℝ) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    Integrable (gramMajorant D u v) :=
  ((compress_integrable hu sheetTail_integrable).const_mul u).const_mul _

theorem gramMajorant_integral (D : ℝ) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    (∫ ξ : Plane, gramMajorant D u v ξ) =
      (gramFactor D * ∫ ξ : Plane, sheetTail ξ) * (v/u)^3 := by
  unfold gramMajorant
  rw [integral_const_mul,integral_const_mul,compress_integral hu sheetTail,smul_eq_mul]
  ring

theorem scaled_weight {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (ξ : Plane) :
    h52Weight ξ ^ 2 ≤ (1+2*π)^5 * ((1+‖compress u ξ‖)/u)^5 := by
  refine (h52Weight_sq ξ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ 5) (by positivity))
  rw [le_div_iff₀ hu]
  linarith [compress_norm hu hu' ξ]

theorem gramMajorant_bound {D u v : ℝ} {f g : Plane → ℂ}
    (hu : 0 < u) (hu' : u ≤ 1) (hf : verticalDecay D u f) (hg : verticalDecay D v g)
    (ξ : Plane) : ‖weighted f ξ‖ * ‖weighted g ξ‖ ≤ gramMajorant D u v ξ := by
  have ht : 0 < 1 + ‖compress u ξ‖ := by positivity
  have h₁ : ‖𝓕 f ξ‖ ≤ u^3 * D / (1 + ‖compress u ξ‖)^8 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hf ξ
  have h₂ : ‖𝓕 g ξ‖ ≤ v^3 * D :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (compress v ξ))) (n:=8))).trans (hg ξ)
  rw [weighted_norm,weighted_norm,mul_mul_mul_comm,← sq]
  refine (mul_le_mul (scaled_weight hu hu' ξ)
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
    (by positivity) (by positivity)).trans_eq ?_
  unfold gramMajorant sheetTail gramFactor
  field_simp
  <;> ring

theorem sheet_mem {D u : ℝ} {f : Plane → ℂ}
    (hu : 0 < u) (hu' : u ≤ 1) (hf : Integrable f) (hd : verticalDecay D u f) :
    MemLp (weighted f) 2 volume :=
  weighted_mem hf (gramMajorant_integrable D hu u) (gramMajorant_bound hu hu' hd hd)

theorem sheet_gram {D u v : ℝ} {f g : Plane → ℂ}
    (hu : 0 < u) (hu' : u ≤ 1) (hf : verticalDecay D u f) (hg : verticalDecay D v g)
    (hf' : MemLp (weighted f) 2 volume) (hg' : MemLp (weighted g) 2 volume) :
    |inner ℝ (hf'.toLp _) (hg'.toLp _)| ≤
      (gramFactor D * ∫ ξ : Plane, sheetTail ξ) * (v/u)^3 :=
  (weighted_gram hf' hg' (gramMajorant_integrable D hu v)
    (gramMajorant_bound hu hu' hf hg)).trans_eq (gramMajorant_integral D hu v)

#print axioms gramMajorant_integrable
#print axioms gramMajorant_integral
#print axioms scaled_weight
#print axioms gramMajorant_bound
#print axioms sheet_mem
#print axioms sheet_gram
end Helmholtz.Instability.Strip
end
