import GeWKBRadialUniform
import TravelUniform

/-!
Lemma 5.2, lines 1504–1507 and 1526. Classification C.
Return from the radial line to the Cartesian source collar.
The uniform constants are independent of x, y and k.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

variable {H : Cylinder} {r₀ : ℝ} {x y : Plane}

theorem dist_slope (hx : 0 < ‖x-y‖) (i : Fin 2) :
    |dirOne (radialDist y) x i| ≤ 1 := by
  have hu : ‖basisVec i‖ = 1 := by
    have hh : ‖basisVec i‖ ^ 2 = 1 := by
      rw [coord_norm]
      fin_cases i <;> simp [basisVec]
    nlinarith [norm_nonneg (basisVec i)]
  apply derivative_bound (axis_one (dist_first hx) i)
  intro t _
  simp only [Function.comp_apply,lineAxis_zero,radialDist,one_mul]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [show lineAxis x i t - y - (x-y) = t • basisVec i by unfold lineAxis; abel,
    norm_smul,hu,mul_one,Real.norm_eq_abs]

def flatMatch (φ a b : ScalarField) (x y : Plane) :=
  ∀ᶠ z in 𝓝 x, φ z = ‖z-y‖ ∧ a z = flatPrincipal ‖z-y‖ ∧ b z = flatSecondary ‖z-y‖

theorem free_collar (hH : TwoOrders H) (hr : 0 < r₀) :
    ∃ M K : ℝ, 0 < M ∧ 1 ≤ K ∧ ∀ k : ℝ, K ≤ k → ∀ x y : Plane, r₀ ≤ ‖x-y‖ →
      ∀ φ a b : ScalarField, flatMatch φ a b x y →
        CollarData φ a b (freesource H y k) M k x := by
  obtain ⟨M,K,hm,hK,h⟩ := collar_radial hH hr
  refine ⟨M,K,hm,hK,?_⟩
  intro k hk x y hx φ a b hf
  have hn := hr.trans_le hx
  have hk₀ := zero_lt_one.trans_le (hK.trans hk)
  have he : ansatz φ a b k =ᶠ[𝓝 x] flatRay k ∘ radialDist y := by
    filter_upwards [hf] with z hz
    rw [ansatz,hz.1,hz.2.1,hz.2.2] <;> rfl
  obtain ⟨h₁,h₂⟩ := h k hk _ hx
  refine ⟨?_,?_⟩
  · rw [he.self_of_nhds]
    exact h₁
  intro i
  have ha := radial_composition (u := radialDist y) (x := x)
    (flatRay_deriv hk₀ hn).differentiableAt (dist_first hn) i
  have hb := radial_composition (u := radialDist y) (x := x)
    (freeRay_deriv hH hk₀ hn).differentiableAt (dist_first hn) i
  have hd : dirOne (ansatz φ a b k) x i = dirOne (flatRay k ∘ radialDist y) x i := by
    rw [dirOne,dirOne,he.fderiv_eq]
  rw [hd,ha,show freesource H y k = freeRay H k ∘ radialDist y by rfl,
    hb,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (dist_slope hn i)).trans h₂

#print axioms dist_slope
#print axioms free_collar
end Helmholtz.Paper.WKB
end
