import Helmholtz.P1S6Oscillator

/-! Lemma 6.3, lines 2513–2555. Class C. Coordinates (z, ζ, α), α=N^3 b, on the enlarged phase space. J is the Riesz identification of covectors with vectors. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Phase (E : Type) := E × E × ℝ

def pos : Phase E →L[ℝ] E := ContinuousLinearMap.fst _ _ _
def mom : Phase E →L[ℝ] E :=
  (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _)
def par : Phase E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
def inject (J : (E →L[ℝ] ℝ) →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] Phase E :=
  (0 : (E →L[ℝ] ℝ) →L[ℝ] E).prod (J.prod 0)
def kinetic : Phase E →L[ℝ] Phase E :=
  ((2:ℝ) • (mom (E:=E))).prod 0
def liftB (N : ℝ) : Phase E →L[ℝ] Phase E :=
  pos.prod (mom.prod (N^3 • par))

theorem pos_le : ‖pos (E:=E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact norm_fst_le x

theorem par_le : ‖par (E:=E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (norm_snd_le x.2).trans (norm_snd_le x)

theorem inject_le {J : (E →L[ℝ] ℝ) →L[ℝ] E} (hj : ‖J‖ ≤ 1) :
    ‖inject J‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖((0:E),J x,(0:ℝ))‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,norm_zero,norm_zero,one_mul]
  exact max_le (norm_nonneg _) (max_le ((J.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hj)) (norm_nonneg _))

theorem kinetic_le : ‖kinetic (E:=E)‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖((2:ℝ) • x.2.1,(0 : E × ℝ))‖ ≤ _
  rw [Prod.norm_def,norm_zero,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  exact max_le (mul_le_mul_of_nonneg_left ((norm_fst_le x.2).trans (norm_snd_le x))
    (by norm_num)) (by positivity)

theorem lift_le {N : ℝ} (hN : 1 ≤ N) : ‖liftB (E:=E) N‖ ≤ N^3 := by
  have hn := one_le_pow₀ (n:=3) hN
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hn)
  intro x
  change ‖(x.1,x.2.1,N^3 * x.2.2)‖ ≤ _
  have h := le_mul_of_one_le_left (norm_nonneg x) hn
  rw [Prod.norm_def,Prod.norm_def,norm_mul,Real.norm_of_nonneg (zero_le_one.trans hn)]
  exact max_le ((norm_fst_le x).trans h)
    (max_le (((norm_fst_le x.2).trans (norm_snd_le x)).trans h)
      (mul_le_mul_of_nonneg_left ((norm_snd_le x.2).trans (norm_snd_le x)) (zero_le_one.trans hn)))

#print axioms pos
#print axioms mom
#print axioms par
#print axioms inject
#print axioms kinetic
#print axioms liftB
#print axioms pos_le
#print axioms par_le
#print axioms inject_le
#print axioms kinetic_le
#print axioms lift_le
end Helmholtz.Instability.P1Flow

