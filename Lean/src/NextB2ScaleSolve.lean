import NextB2ScaleBall

/-! A separate length for each difference step ensures that the
four error terms can all be absorbed with absolute constants. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Scales
open Helmholtz.Data Helmholtz.Interfaces
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3400000

variable {a b : Medium} {f : Plane → ℝ} {j : ℕ} {h M r : ℝ}

theorem scaled_shift (p : Prior f M) (hj : j < 4) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ x y, ‖iteratedFDeriv ℝ (j+1) f x - iteratedFDeriv ℝ (j+1) f y‖ ≤ D*‖x-y‖)
    (hh : 0 < h) (hr : 0 < r) :
    h^(j+2)*jetNorm f (j+1) ≤ r*(h^(j+3)*D)+(2/r)*(h^(j+1)*jetNorm f j) := by
  refine (mul_le_mul_of_nonneg_left (p.shift hj hd hb (mul_pos hr hh))
    (pow_nonneg hh.le (j+2))).trans_eq ?_
  rw [pow_add,pow_add,pow_add]
  field_simp <;> ring

theorem solve {x₀ x₁ x₂ x₃ x₄ u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₀ : x₀ ≤ x₁+u)
    (h₁ : x₁ ≤ 8*x₂+(2/8)*x₀)
    (h₂ : x₂ ≤ 64*x₃+(2/64)*x₁)
    (h₃ : x₃ ≤ 512*x₄+(2/512)*x₂)
    (h₄ : x₄ ≤ 4096*v+(2/4096)*x₃) :
    x₀ ≤ 10^10*(u+v) ∧ x₁ ≤ 10^10*(u+v) ∧ x₂ ≤ 10^10*(u+v) := by
  constructor
  · linarith only [hu,hv,h₀,h₁,h₂,h₃,h₄]
  constructor <;> linarith only [hu,hv,h₀,h₁,h₂,h₃,h₄]

def cost (M : ℝ) := 10^10*(price+M)

theorem cost_pos (hm : 0 ≤ M) : 0 < cost M :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg price_pos hm)

theorem scaled (p : Prior (perturbE a b) M) (hh : 0 < h) (hx : energyError a b ≤ h^6) :
    jetNorm (perturbE a b) 0 ≤ cost M*h^5 ∧
    jetNorm (perturbE a b) 1 ≤ cost M*h^4 ∧
    jetNorm (perturbE a b) 2 ≤ cost M*h^3 := by
  let f := perturbE a b
  have h₀ : h*jetNorm f 0 ≤ h^2*jetNorm f 1 + price*h^6 :=
    (first_bound p hh).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx price_pos.le))
  have h₁ := scaled_shift p (by decide : 0 < 4) (p.pos (by decide : 2 ≤ 4))
    (p.lip (by decide : 1 < 4)) hh (by norm_num : (0:ℝ) < 8)
  have h₂ := scaled_shift p (by decide : 1 < 4) (p.pos (by decide : 3 ≤ 4))
    (p.lip (by decide : 2 < 4)) hh (by norm_num : (0:ℝ) < 64)
  have h₃ := scaled_shift p (by decide : 2 < 4) (p.pos (by decide : 4 ≤ 4))
    (p.lip (by decide : 3 < 4)) hh (by norm_num : (0:ℝ) < 512)
  have h₄ := scaled_shift p (by decide : 3 < 4) p.nonneg p.last hh
    (by norm_num : (0:ℝ) < 4096)
  simp only [Nat.reduceAdd,pow_one] at h₁ h₂ h₃ h₄
  obtain ⟨h₀',h₁',h₂'⟩ := solve (mul_nonneg price_pos.le (by positivity))
    (mul_nonneg (pow_nonneg hh.le 6) p.nonneg) h₀ h₁ h₂ h₃ h₄
  refine ⟨le_of_mul_le_mul_left (h₀'.trans_eq ?_) hh,
    le_of_mul_le_mul_left (h₁'.trans_eq ?_) (pow_pos hh 2),
    le_of_mul_le_mul_left (h₂'.trans_eq ?_) (pow_pos hh 3)⟩ <;> unfold cost <;> ring

end Helmholtz.Simple.Upper.HalfOrder.Scales
end
