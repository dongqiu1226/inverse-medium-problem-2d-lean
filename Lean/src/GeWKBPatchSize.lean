import GeWKBCompare

/-!
Lemma 5.2, lines 1526–1527. Classification C.
For ε = k^{-1/2}, the value mismatch is bounded by a multiple of ε³.
The derivative mismatch costs ε. The phase derivative is explicit.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {φ a b c : ScalarField} {v : IncidentField} {x : Plane} {k M ε P : ℝ}

theorem axis_mismatch (hφ : LocalC φ x) (ha : DifferentiableAt ℝ a x)
    (hc : DifferentiableAt ℝ c x) (hb : DifferentiableAt ℝ b x)
    (hk : 0 < k) (i : Fin 2) :
    ‖dirOne (ansatz φ a c k) x i - dirOne (ansatz φ a b k) x i‖ ≤
      |dirOne φ x i| * |c x-b x| + |dirOne c x i - dirOne b x i|/k := by
  rw [difference_axis hφ ha hc hb,norm_div,norm_mul Complex.I,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) hk.le).trans_eq ?_
  simp only [norm_mul,freq,Complex.norm_I,pulse_norm,one_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  field_simp
  <;> ring

def CollarData (φ a b : ScalarField) (v : IncidentField) (M k : ℝ) (x : Plane) :=
  ‖ansatz φ a b k x - v x‖ ≤ M/k^2 ∧
  ∀ i : Fin 2, ‖dirOne (ansatz φ a b k) x i - dirOne v x i‖ ≤ M/k

theorem patch_size (hφ : LocalC φ x) (ha : DifferentiableAt ℝ a x)
    (hc : DifferentiableAt ℝ c x) (hb : DifferentiableAt ℝ b x)
    (hk : 0 < k) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hscale : k*ε^2 = 1)
    (hm : 0 ≤ M) (hp : 0 ≤ P) (hd : CollarData φ a b v M k x)
    (hp' : ∀ i, |dirOne φ x i| ≤ P) (h₁ : |c x-b x| ≤ M*ε)
    (h₂ : ∀ i, |dirOne c x i - dirOne b x i| ≤ M/ε) :
    ‖ansatz φ a c k x - v x‖ ≤ 2*M*ε^3 ∧
    ∀ i : Fin 2, ‖dirOne (ansatz φ a c k) x i - dirOne v x i‖ ≤ (P+2)*M*ε := by
  have hs : k⁻¹ = ε^2 := by
    rw [← one_div,div_eq_iff hk.ne',mul_comm]
    exact hscale.symm
  have hd₁ : M/k ≤ M*ε := by
    rw [div_eq_mul_inv,hs,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε.le hε₁) hm
  constructor
  · have ht := norm_add_le (ansatz φ a c k x - ansatz φ a b k x)
      (ansatz φ a b k x - v x)
    rw [sub_add_sub_cancel,difference_size φ a b c hk] at ht
    refine ht.trans ((add_le_add (div_le_div_of_nonneg_right h₁ hk.le) hd.1).trans ?_)
    simp only [div_eq_mul_inv,← inv_pow,hs]
    nlinarith only [mul_le_mul_of_nonneg_left hε₁
      (by positivity : 0 ≤ M*ε^3)]
  intro i
  have ht := norm_add_le (dirOne (ansatz φ a c k) x i - dirOne (ansatz φ a b k) x i)
    (dirOne (ansatz φ a b k) x i - dirOne v x i)
  rw [sub_add_sub_cancel] at ht
  refine ht.trans ((add_le_add (axis_mismatch hφ ha hc hb hk i) (hd.2 i)).trans ?_)
  have h₃ := mul_le_mul (hp' i) h₁ (abs_nonneg _) hp
  have h₄ := div_le_div_of_nonneg_right (h₂ i) hk.le
  have h₅ : M/ε/k = M*ε := by
    rw [div_eq_mul_inv (M/ε),hs]
    field_simp
  linarith only [h₃,h₄,h₅,hd₁]

#print axioms axis_mismatch
#print axioms patch_size
end Helmholtz.Paper.WKB
end
