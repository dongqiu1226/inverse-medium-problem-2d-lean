import Helmholtz.P1S5CutRate
import WFB3PhysicalPair

/-!
The two elementary perturbations in Theorem 1.2, lines 2104–2114.
Use one real bump with a plateau. Both estimates allow arbitrary
positive real frequencies N greater than or equal to one.
-/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Helmholtz.Data Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1200000

def profile : ContDiffBump (0:Plane) := ⟨1/4,3/8,by norm_num,by norm_num⟩

def oscillatory (N : ℝ) (z : Plane) := profile z * Real.cos (N * z 0)

def localized (N : ℝ) (z : Plane) := profile (N • z)

variable {N : ℝ}

theorem profile_off {z : Plane} (hz : 1/2 ≤ ‖z‖) : profile z = 0 := by
  apply profile.zero_of_le_dist
  rw [dist_zero_right]
  change (3:ℝ)/8 ≤ _
  linarith

theorem oscillatory_support (N : ℝ) : tsupport (oscillatory N) ⊆ closedBall 0 (1/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  exact hz (by rw [oscillatory,profile_off h.le,zero_mul])

theorem localized_support (hN : 1 ≤ N) : tsupport (localized N) ⊆ closedBall 0 (1/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  apply hz
  apply profile_off
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hN)]
  exact h.le.trans (le_mul_of_one_le_left (norm_nonneg _) hN)

theorem precompose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} {i : ℕ} {f : E → ℝ} (g : Plane →L[ℝ] E)
    (hg : ‖g‖ ≤ N) (hf : ContDiff ℝ i f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B) (z : Plane) :
    ‖iteratedFDeriv ℝ i (f ∘ g) z‖ ≤ B * N^i := by
  rw [g.iteratedFDeriv_comp_right hf z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (hb _) (pow_le_pow_left₀ (norm_nonneg _) hg i)
    (by positivity) ((norm_nonneg _).trans (hb (g z)))

theorem cosine_bound (hN : 1 ≤ N) (i : ℕ) (z : Plane) :
    ‖iteratedFDeriv ℝ i (fun x : Plane => Real.cos (N*x 0)) z‖ ≤ N^i := by
  let g : Plane →L[ℝ] ℝ := N • EuclideanSpace.proj 0
  have hg : ‖g‖ ≤ N := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro x
    change ‖N*x 0‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs N,abs_of_pos (zero_lt_one.trans_le hN)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (by linarith)
  have hf (x : ℝ) : ‖iteratedFDeriv ℝ i Real.cos x‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one i x
  exact (precompose g hg Real.contDiff_cos hf z).trans_eq (one_mul _)

theorem profile_scales (r : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℝ, 1 ≤ N →
      scaled (oscillatory N) r A N⁻¹ 0 ∧ scaled (localized N) r A N⁻¹ 0 := by
  obtain ⟨B,hB,hb⟩ := compact_derivatives (N:=r) profile.hasCompactSupport profile.contDiff
  refine ⟨2^r*B,by positivity,?_⟩
  intro N hN
  have hn := zero_lt_one.trans_le hN
  have hs (i : ℕ) : (N⁻¹)^(0-(i:ℝ)) = N^i := by
    rw [zero_sub,Real.inv_rpow hn.le,Real.rpow_neg hn.le,inv_inv,Real.rpow_natCast]
  constructor
  · have hf : ContDiff ℝ r (fun x : Plane => Real.cos (N*x 0)) := by fun_prop
    have hp : ContDiff ℝ r (fun x => profile x) := profile.contDiff
    refine ⟨hp.mul hf,?_⟩
    intro j hj z
    rw [hs]
    apply (norm_iteratedFDeriv_mul_le hp hf z (n:=j) (by exact_mod_cast hj)).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*B*N^j := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
        have hc := (cosine_bound hN (j-i) z).trans (pow_le_pow_right₀ hN (Nat.sub_le j i))
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _ hi' z) (by positivity))
          hc (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (binomial_budget hj) hB.le) (by positivity)
  · let g : Plane →L[ℝ] Plane := N • ContinuousLinearMap.id ℝ Plane
    have hg : ‖g‖ ≤ N := by
      apply ContinuousLinearMap.opNorm_le_bound _ hn.le
      intro z
      change ‖N • z‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs N,abs_of_pos hn]
    have hp : ContDiff ℝ r (fun x => profile x) := profile.contDiff
    refine ⟨hp.comp g.contDiff,?_⟩
    intro j hj z
    rw [hs]
    exact (precompose g hg (hp.of_le (by exact_mod_cast hj)) (hb j hj) z).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num)))
        (by positivity))

#print axioms profile_off
#print axioms oscillatory_support
#print axioms localized_support
#print axioms precompose
#print axioms cosine_bound
#print axioms profile_scales
end Helmholtz.P1S5Flow.Perturb
end
