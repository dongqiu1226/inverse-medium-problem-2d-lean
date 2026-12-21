import NextA2Inverse
import ScMedia

/-! Bounds for the scalar multipliers and the input weight, expressed
in the same constants as the variable-coefficient profiles. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter LongChain EscapeGraph
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (plateau plateau_compact spatial_map)
open scoped Topology ContDiff

variable {l u L c h C : ℝ} {m n : Plane → ℝ} {θ : Plane → ℝ} {t : Plane → ℂ}

def castReal (θ : Plane → ℝ) (x : Plane) : ℂ := θ x

def WeightControl (w : Plane → ℝ) (C : ℝ) :=
  Continuous w ∧ (∀ x, |w x| ≤ C) ∧ ∀ x y, |w y-w x| ≤ C*‖x-y‖

theorem WeightControl.mono {w : Plane → ℝ} (hw : WeightControl w c) (hc : c ≤ C) :
    WeightControl w C :=
  ⟨hw.1,fun x => (hw.2.1 x).trans hc,
    fun x y => (hw.2.2 x y).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩

theorem WeightControl.operator {w : Plane → ℝ} (hw : WeightControl w C) (hc : 0 ≤ C) :
    ∃ W : Op, ActsBy W (castReal w) := by
  obtain ⟨W,_,ha⟩ := spatial_map hw.1.measurable hc hw.2.1
  exact ⟨W,ha⟩

theorem weight_control (hl : 0 < l) (hu : l ≤ u) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : Plane → ℝ}, Media m n l u L →
      WeightControl (inputWeight m n) C := by
  obtain ⟨ρ,hr⟩ := range_cut hl hu
  let f := weightExt ρ
  have hf : ContDiff ℝ ∞ f := hr.weight_smooth
  have hk : HasCompactSupport f := hr.weight_compact
  obtain ⟨p,hp⟩ := hf.continuous.norm.exists_forall_ge_of_hasCompactSupport hk.norm
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd' : HasCompactSupport (fderiv ℝ f) := hk.fderiv ℝ
  obtain ⟨q,hq⟩ := hd.continuous.norm.exists_forall_ge_of_hasCompactSupport hd'.norm
  have hp' : 0 < L := zero_lt_one.trans_le hL
  refine ⟨1+‖f p‖+‖fderiv ℝ f q‖*L,by positivity,?_⟩
  intro m n hm
  rw [← hr.weight_sample hm.toValues]
  refine ⟨hf.continuous.comp hm.pair.cont,?_,?_⟩
  · intro x
    rw [← Real.norm_eq_abs]
    exact (hp _).trans (by linarith [show 0 ≤ ‖fderiv ℝ f q‖*L by positivity])
  intro x y
  rw [← Real.norm_eq_abs]
  have he := (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => hq z)
    (mem_univ (samplePair m n x)) (mem_univ (samplePair m n y))
  refine he.trans ((mul_le_mul_of_nonneg_left (hm.pair.diff x y) (norm_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)

theorem cast_smooth (hθ : plateau θ (4/3) (3/2)) : ContDiff ℝ ∞ (castReal θ) :=
  Complex.ofRealCLM.contDiff.comp hθ.1

theorem cast_compact (hθ : plateau θ (4/3) (3/2)) : HasCompactSupport (castReal θ) :=
  (plateau_compact hθ).comp_left Complex.ofReal_zero

theorem cast_one (hθ : plateau θ (4/3) (3/2)) (x : Plane) (hx : ‖x‖ ≤ 4/3) :
    castReal θ x = 1 := by simp [castReal,hθ.2.2.2.1 x hx]

theorem cast_complement (hθ : plateau θ (4/3) (3/2)) (x : Plane) :
    ‖1-castReal θ x‖ ≤ 1 := by
  rw [castReal,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(hθ.2.1 x).2],by linarith [(hθ.2.1 x).1]⟩

theorem cast_operator (hθ : plateau θ (4/3) (3/2)) :
    ∃ V : Op, ActsBy V (castReal θ) := by
  obtain ⟨V,_,ha⟩ := spatial_map hθ.1.continuous.measurable zero_le_one
    (fun x => (abs_of_nonneg (hθ.2.1 x).1).trans_le (hθ.2.1 x).2)
  exact ⟨V,ha⟩

theorem kernel_cont (ht : ContDiff ℝ ∞ t) (hk : HasCompactSupport t)
    (hh : 0 < h) : Continuous (physical t h) := by
  obtain ⟨b,hb,_⟩ := realization hh ht hk
  rw [← hb]
  exact b.continuous

theorem kernel_control (ht : ContDiff ℝ ∞ t) (hk : HasCompactSupport t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℝ}, 0 < h → ∀ z, ‖physical t h z‖ ≤ base h C z := by
  have hs : ContDiff ℝ ∞ (t ∘ scaled 1) := ht.comp (by unfold scaled; fun_prop)
  have hf := scaled_compact hk (h:=1) zero_lt_one
  obtain ⟨A,ha,h₀⟩ := inverse_moment 0 hs hf
  obtain ⟨B,hb,h₄⟩ := inverse_moment 4 hs hf
  refine ⟨16*(A+B),by positivity,?_⟩
  intro h hh z
  refine physical_bound hh (fun v => fourth_bound (norm_nonneg v) (norm_nonneg _)
    ?_ (h₄ v)) z
  simpa only [pow_zero,one_mul,planeProfile,Function.comp_def] using h₀ v

theorem kernel_rep {T : ℝ → Op} (hT : SymbolOf T t) (ht : ContDiff ℝ ∞ t)
    (hk : HasCompactSupport t) (hh : 0 < h) :
    integralRep (T h) (fun x y => physical t h (x-y)) := by
  have hc : Continuous (scaled h) := by unfold scaled; fun_prop
  exact multiplier_kernel physical_inverse (ht.continuous.comp hc) (scaled_compact hk hh)
    (hT h hh)

end Helmholtz.Nontrapping.ShellGain.Arc
end
