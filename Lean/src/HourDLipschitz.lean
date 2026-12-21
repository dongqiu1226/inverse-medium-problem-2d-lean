import HourDOptics

/-! The C¹,¹ branch. Project the complex contrast onto the real axis.
The bound on first derivatives is deduced using the prescribed exterior
value. No separate derivative cap is imposed on the family. -/
noncomputable section
open Set Filter
open scoped Topology NNReal
open Helmholtz.Data (Medium Plane)
open Helmholtz.Nontrapping.PhysicalPrior (carrier C11)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast)
namespace Helmholtz.HourD

def JetLip (M : ℝ) (m : Plane → ℝ) : Prop :=
  ContDiff ℝ 1 m ∧ ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ M*‖x-y‖

variable {m : Plane → ℝ} {M : ℝ}

theorem raw_lip {u : Medium} (hM : 0 ≤ M) (h : C11 M u) : JetLip M u.n := by
  have he : (fun x => Complex.reCLM (carrier u x) + 1) = u.n := by
    funext x
    simp [carrier]
  have hd (x : Plane) : HasFDerivAt u.n (Complex.reCLM.comp (fderiv ℝ (carrier u) x)) x := by
    have ht := ((Complex.reCLM.hasFDerivAt).comp x (h.2.1 x).hasFDerivAt).add_const 1
    change HasFDerivAt (fun y => Complex.reCLM (carrier u y) + 1) _ _ at ht
    rwa [he] at ht
  have hh (x y : Plane) : ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ M*‖x-y‖ := by
    rw [(hd x).fderiv,(hd y).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hb := ((fderiv ℝ (carrier u) x - fderiv ℝ (carrier u) y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (h.2.2 y x) (norm_nonneg v))
    apply le_trans _ ((Complex.abs_re_le_norm _).trans hb)
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply,Complex.sub_re,Real.norm_eq_abs,le_refl]
  have hl : LipschitzWith (⟨M,hM⟩ : ℝ≥0) (fderiv ℝ u.n) :=
    lipschitzWith_iff_norm_sub_le.mpr hh
  exact ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hd x).differentiableAt,hl.continuous⟩,hh⟩

theorem JetLip.metric (hm : JetLip M m) : MetricClass m M := by
  have hd : ContDiff ℝ 1 (contrast m) := hm.1.sub contDiff_const
  have hg (x : Plane) : fderiv ℝ (contrast m) x = fderiv ℝ m x :=
    (((hm.1.differentiable one_ne_zero x).hasFDerivAt).sub_const 1).fderiv
  exact Or.inl ⟨hd,fun x y => by rw [hg,hg]; exact hm.2 x y⟩

theorem JetLip.limit {f : ℕ → Plane → ℝ} (hd : ContDiff ℝ 1 m)
    (hf : ∀ i, JetLip M (f i)) (ht : convergesC1 f m) : JetLip M m := by
  refine ⟨hd,?_⟩
  intro x y
  exact le_of_tendsto (((limit_derivative ht x).sub (limit_derivative ht y)).norm)
    (Eventually.of_forall fun i => (hf i).2 x y)

theorem JetLip.grad (hM : 0 ≤ M) (hm : JetLip M m) (hf : flatOutside m 1) (x : Plane) :
    ‖fderiv ℝ m x‖ ≤ 3*M := by
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · let y : Plane := (2:ℝ) • Acoustic.direction 0
    have hy : ‖y‖ = 2 := by simp [y,norm_smul,Acoustic.unit_direction]
    have hu := hm.2 x y
    rw [hf.deriv (show 1 < ‖y‖ by linarith),sub_zero] at hu
    exact hu.trans (by nlinarith [norm_sub_le x y])
  rw [hf.deriv hx,norm_zero]
  positivity

theorem JetLip.holder (hM : 0 ≤ M) (hm : JetLip M m) (hf : flatOutside m 1)
    (x y : Plane) :
    ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ 6*M*‖x-y‖^(1/4:ℝ) := by
  by_cases he : x = y
  · rw [he,sub_self,norm_zero]
    positivity
  rcases le_total ‖x-y‖ 1 with hs|hs
  · have ht := Real.rpow_le_rpow_of_exponent_ge
      (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hs (by norm_num : (1/4:ℝ) ≤ 1)
    rw [Real.rpow_one] at ht
    exact (hm.2 x y).trans (mul_le_mul (by linarith) ht (norm_nonneg _) (by positivity))
  · have ht := Real.one_le_rpow hs (by norm_num : (0:ℝ) ≤ 1/4)
    refine (norm_sub_le _ _).trans ?_
    nlinarith [hm.grad hM hf x,hm.grad hM hf y]

#print axioms raw_lip
#print axioms JetLip.holder
end Helmholtz.HourD
end
