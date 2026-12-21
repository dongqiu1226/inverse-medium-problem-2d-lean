import Helmholtz.P1Truncate

/-!
Class C. Lemma 5.9, source/main.tex 3118–3127.
Adapt the single-scale argument in OuScaled and OuInterpolation
to Data.Plane, independently of scattering and the observation map.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.P1Stretch Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
set_option maxHeartbeats 1300000


def scaled (f : Plane → ℝ) (N : ℕ) (A h s : ℝ) : Prop :=
  ContDiff ℝ N f ∧ ∀ i ≤ N, ∀ z : Plane, ‖iteratedFDeriv ℝ i f z‖ ≤ A*h^(s-(i:ℝ))

variable {f g : Plane → ℝ} {N : ℕ} {A B h s t : ℝ}

theorem scaled.bound (hf : scaled f N A h s) (z : Plane) : |f z| ≤ A*h^s := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,sub_zero]
    using hf.2 0 (Nat.zero_le _) z

theorem scaled.mono (hf : scaled f N A h s) (hh : 0 < h) (hA : A ≤ B) :
    scaled f N B h s :=
  ⟨hf.1,fun i hi z ↦ (hf.2 i hi z).trans (mul_le_mul_of_nonneg_right hA (by positivity))⟩

theorem scaled.relax (hf : scaled f N A h s) (hA : 0 ≤ A) (hh : 0 < h) (hu : h ≤ 1)
    (ht : t ≤ s) : scaled f N A h t := by
  refine ⟨hf.1,fun i hi z ↦ (hf.2 i hi z).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh hu (by linarith)) hA

theorem scaled.changeOrder (hf : scaled f N A h s) (hh : 0 < h) (t : ℝ) :
    scaled f N (A*h^(s-t)) h t := by
  refine ⟨hf.1,fun i hi z ↦ (hf.2 i hi z).trans_eq ?_⟩
  rw [mul_assoc,← Real.rpow_add hh,sub_add_sub_cancel]

theorem scaled.plus (hf : scaled f N A h s) (hg : scaled g N B h s) :
    scaled (f+g) N (A+B) h s := by
  refine ⟨hf.1.add hg.1,fun i hi z ↦ ?_⟩
  have hf' : ContDiff ℝ i f := hf.1.of_le (by exact_mod_cast hi)
  have hg' : ContDiff ℝ i g := hg.1.of_le (by exact_mod_cast hi)
  rw [iteratedFDeriv_add hf' hg',Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 _ hi _) (hg.2 _ hi _))

theorem scaled.times (hf : scaled f N A h s) (b : ℝ) :
    scaled (fun z ↦ b*f z) N (|b| * A) h s := by
  refine ⟨contDiff_const.mul hf.1,fun i hi z ↦ ?_⟩
  have hf' : ContDiff ℝ i f := hf.1.of_le (by exact_mod_cast hi)
  change ‖iteratedFDeriv ℝ i (b • f) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hf'.contDiffAt,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 i hi z) (abs_nonneg _)

#print axioms scaled.bound
#print axioms scaled.mono
#print axioms scaled.relax
#print axioms scaled.changeOrder
#print axioms scaled.plus
#print axioms scaled.times

theorem near_power {β h r : ℝ} (hh : 0 < h) (hb : 0 < β) (hu : β ≤ 1)
    (hr : 0 ≤ r) (hn : r ≤ h) : h^(β-1)*r ≤ r^β := by
  rcases hr.eq_or_lt with hr0 | hp
  · subst r
    simp [Real.zero_rpow hb.ne']
  calc
    _ ≤ r^(β-1)*r := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hp hn (by linarith)) hr
    _ = _ := by rw [← Real.rpow_add_one hp.ne',sub_add_cancel]

variable {f : Plane → ℝ} {l : ℕ} {A β h : ℝ}

theorem scaled.last_bound (hf : scaled f (l+1) A h ((l:ℝ)+β))
    (x : Plane) : ‖iteratedFDeriv ℝ l f x‖ ≤ A*h^β := by
  simpa only [add_sub_cancel_left] using hf.2 l (Nat.le_succ _) x

theorem scaled.last_variation (hf : scaled f (l+1) A h ((l:ℝ)+β))
    (x y : Plane) :
    ‖iteratedFDeriv ℝ l f x-iteratedFDeriv ℝ l f y‖ ≤ A*h^(β-1)*‖x-y‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ l f) :=
    hf.1.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self l)
  have hb : ∀ z, ‖fderiv ℝ (iteratedFDeriv ℝ l f) z‖ ≤ A*h^(β-1) := by
    intro z
    rw [norm_fderiv_iteratedFDeriv]
    have t := hf.2 (l+1) le_rfl z
    rw [Nat.cast_add,Nat.cast_one,add_sub_add_left_eq_sub] at t
    exact t
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hd z) (fun z _ ↦ hb z) (mem_univ y) (mem_univ x)

theorem scaled.holder (hf : scaled f (l+1) A h ((l:ℝ)+β))
    (hA : 0 ≤ A) (hh : 0 < h) (hb : 0 < β) (hu : β ≤ 1) (x y : Plane) :
    ‖iteratedFDeriv ℝ l f x-iteratedFDeriv ℝ l f y‖ ≤ (2*A)*‖x-y‖^β := by
  rcases le_total ‖x-y‖ h with hs | hs
  · refine (hf.last_variation x y).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (near_power hh hb hu (norm_nonneg _) hs) hA).trans
      (mul_le_mul_of_nonneg_right (by linarith : A ≤ 2*A) (by positivity))
  · have ht := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hs hb.le) hA
    linarith [norm_sub_le (iteratedFDeriv ℝ l f x) (iteratedFDeriv ℝ l f y),
      hf.last_bound x,hf.last_bound y]

#print axioms near_power
#print axioms scaled.last_bound
#print axioms scaled.last_variation
#print axioms scaled.holder

theorem scaled.low_order (hf : scaled f (l+1) A h ((l:ℝ)+β))
    (hA : 0 ≤ A) (hh : 0 < h) (hu : h ≤ 1) (hb : 0 < β) :
    ∀ i ≤ l, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ A := by
  intro i hi z
  refine (hf.2 i (by omega) z).trans (mul_le_of_le_one_right hA ?_)
  apply Real.rpow_le_one hh.le hu
  have hi' : (i:ℝ) ≤ l := by exact_mod_cast hi
  linarith


#print axioms scaled.low_order
end Helmholtz.P1S5Flow
end
