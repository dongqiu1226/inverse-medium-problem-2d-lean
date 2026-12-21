import CnSpaceEnergy

/-!
Appendix A, lines 2776–2785. Completing one square at scale A r⁴ trades a curvature L² bound of A r⁶ for a reaction coefficient of order r⁴. The power n² is harmless under dyadic iteration.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def potential (w : ℝ) (K z : ℝ → ℝ) (n : ℕ) (u : ℝ) :=
  -(2*(n:ℝ))*w*K u*(z u)^2

variable {w A r : ℝ} {n : ℕ} {K z b : ℝ → ℝ}

theorem absorb_point {S : ℝ} (hA : 0 < A) (hr : 0 < r) (hw : 0 < w)
    (hs : ∀ u ∈ Icc (0:ℝ) 1, (z u)^2 ≤ S) (K : ℝ → ℝ) (n : ℕ)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    potential w K z n u ≤ ((n:ℝ)^2*A*r^4)*(w*(z u)^2) + (S/(A*r^4))*(w*(K u)^2) := by
  have hf := mul_nonneg (sq_nonneg ((n:ℝ)*(A*r^4)+K u))
    (sq_nonneg (z u))
  have hg := mul_le_mul_of_nonneg_right (hs _ hu)
    (sq_nonneg (K u))
  unfold potential
  field_simp
  <;> nlinarith only [hf,hg]

theorem absorption {I D : ℝ} (hI : 0 ≤ I) (hA : 1 ≤ A) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (n:ℝ)^2*A*r^4*I + ((1+r^2*I+D/r^2)/(A*r^4))*(A*r^6) ≤
      reaction A r n*(1+I)+D := by
  have hp := zero_lt_one.trans_le hA
  have hq := zero_lt_one.trans_le hr
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 1 ≤ (n:ℝ)^2*A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) hA
  have h₃ : r^2 ≤ r^4 := pow_le_pow_right₀ hr (by norm_num)
  have h₄ : r^4 ≤ (n:ℝ)^2*A*r^4 := le_mul_of_one_le_left (by positivity) h₂
  have he : ((1+r^2*I+D/r^2)/(A*r^4))*(A*r^6) = r^2+r^4*I+D := by
    field_simp
    <;> ring
  rw [he,reaction]
  nlinarith only [h₃,h₄,sq_nonneg r,mul_le_mul_of_nonneg_right h₄ hI]

theorem potential_bound (hw : 0 < w) (hA : 1 ≤ A) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hz : Continuous z) (hb : Continuous b) (hd : ∀ s, HasDerivAt z (b s) s)
    (he : ∃ u ∈ Icc (0:ℝ) 1, (z u)^2 ≤ 1)
    (hk : Continuous K) (hG : mass w K ≤ A*r^6) :
    (∫ u in (0:ℝ)..1, potential w K z n u) ≤
      reaction A r n * (1+mass w z) + diss w b := by
  let S := 1+r^2*mass w z+diss w b/r^2
  have ha := zero_lt_one.trans_le hA
  have hp := zero_lt_one.trans_le hr
  have hI := mass_nn hw z
  have hD := diss_nn hw b
  have h₀ : 0 ≤ S := by unfold S; positivity
  have hs (y : ℝ) (hy : y ∈ Icc 0 1) : (z y)^2 ≤ S :=
    anchor_bound hw (by positivity) hz hb hd he hy
  have h₁ : Continuous (potential w K z n) :=
    (continuous_const.mul hk).mul (hz.pow 2)
  have h₂ : Continuous (fun y ↦ w*(z y)^2) := continuous_const.mul (hz.pow 2)
  have h₃ : Continuous (fun y ↦ w*(K y)^2) := continuous_const.mul (hk.pow 2)
  have hi := (h₂.intervalIntegrable (μ := volume) 0 1).const_mul ((n:ℝ)^2*A*r^4)
  have hj := (h₃.intervalIntegrable (μ := volume) 0 1).const_mul (S/(A*r^4))
  have hu := intervalIntegral.integral_mono_on zero_le_one (h₁.intervalIntegrable _ _)
    (hi.add hj) (absorb_point ha hp hw hs K n)
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul (S/(A*r^4))] at hu
  apply hu.trans
  apply le_trans _ (absorption hI hA hr hn (D := diss w b))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hG
    (show 0 ≤ S/(A*r^4) by positivity))

#print axioms absorb_point
#print axioms absorption
#print axioms potential_bound

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
