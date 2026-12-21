import Helmholtz.P1S6Moderate

/-! Lemma 6.3, lines 2513–2555. Class C. Operations in the transport symbol recursion. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Moderate

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {a : ℝ → Phase E → F}

theorem constant (v : F) : Moderate (E:=E) (fun _ _ => v) := by
  refine ⟨fun _ _ => contDiff_const,fun n => ⟨max 1 ‖v‖,0,le_max_left _ _,fun N _ x _ => ?_⟩⟩
  rw [pow_zero,mul_one]
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact le_max_right _ _
  | succ n =>
    rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

theorem linear (ha : Moderate a) (L : F →L[ℝ] G) :
    Moderate (fun N x => L (a N x)) := by
  refine ⟨fun N hn => L.contDiff.comp (ha.smooth N hn),fun n => ?_⟩
  obtain ⟨C,D,hC,h⟩ := ha.bound n
  refine ⟨max 1 (‖L‖*C),D,le_max_left _ _,fun N hn x hx => ?_⟩
  have hs := (contDiff_infty.mp (ha.smooth N hn) n).contDiffAt (x:=x)
  apply (L.norm_iteratedFDeriv_comp_left hs (n:=n) le_rfl).trans
  refine (mul_le_mul_of_nonneg_left (h N hn x hx) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans hn) _)

theorem neg (ha : Moderate a) : Moderate (fun N x => -a N x) :=
  ha.linear (-ContinuousLinearMap.id ℝ F)

theorem df (ha : Moderate a) : Moderate (fun N => fderiv ℝ (a N)) := by
  refine ⟨fun N hn => (contDiff_infty_iff_fderiv.mp (ha.smooth N hn)).2,fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := ha.bound (n+1)
  refine ⟨C,L,hC,fun N hn x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h N hn x hx

theorem direction (ha : Moderate a) (w : Phase E) :
    Moderate (fun N x => fderiv ℝ (a N) x w) :=
  ha.df.linear (ContinuousLinearMap.apply ℝ F w)

theorem product {g : ℝ → Phase E → ℝ} (hg : Moderate g) (ha : Moderate a) :
    Moderate (fun N x => g N x • a N x) := by
  refine ⟨fun N hn => (hg.smooth N hn).smul (ha.smooth N hn),fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := hg.upto n
  obtain ⟨D,M,hD,j⟩ := ha.upto n
  refine ⟨2^n*C*D,L+M,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC) hD,fun N hn x hx => ?_⟩
  refine (smul_bound (hg.smooth N hn) (ha.smooth N hn) (h N hn x hx) (j N hn x hx)).trans_eq ?_
  rw [pow_add]
  ring

#print axioms constant
#print axioms linear
#print axioms neg
#print axioms df
#print axioms direction
#print axioms product
end Moderate
end Helmholtz.Instability.P1Flow

