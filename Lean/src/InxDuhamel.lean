import InxWindow

/-!
TeX 2408–2423. A norm estimate for the localized Duhamel integral
via the fundamental theorem on [0,π]. We isolate the two cutoff
replacement errors, the near derivative and the off-diagonal term.
-/
noncomputable section
open Set
open scoped Real

namespace Helmholtz.Instability.Sphere
open Helmholtz.Optimality.AngularParity
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {D : ℕ → Submodule ℂ E} {U : ℝ → E →L[ℂ] E}
  {A C B : E →L[ℂ] E} {T : E →L[ℂ] V} {w d : E} {δ : ℝ}

def Separated (U : ℝ → E →L[ℂ] E) (C B : E →L[ℂ] E) (T : E →L[ℂ] V)
    (δ : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) π, ∀ x : E, ‖T (U t (C (x - B x)))‖ ≤ δ*‖x‖

theorem split_window (hU : ∀ t, ∀ x : E, ‖U t x‖ = ‖x‖)
    (hs : Separated U C B T δ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) π) (x : E) :
    ‖T (U t (C x))‖ ≤ ‖T‖*‖C‖*‖B x‖ + δ*‖x‖ := by
  have h : T (U t (C x)) = T (U t (C (B x))) + T (U t (C (x - B x))) := by
    simp only [map_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hs t ht x))
  refine (T.le_opNorm _).trans ?_
  rw [hU,mul_assoc]
  exact mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _)

theorem path_bound (hd : Degrees D U A) (hw : Windowed D C w d)
    (hU : ∀ t, ∀ x : E, ‖U t x‖ = ‖x‖)
    (hs : Separated U C B T δ) (ν : ℝ) :
    ‖T (path U C ν w π) - T (path U C ν w 0)‖ ≤
      π * (‖T‖*‖C‖*‖B (defect ν w d)‖ + δ*‖defect ν w d‖) := by
  let F (t : ℝ) := T (path U C ν w t)
  let v (t : ℝ) :=
    T ((Complex.I*turn (-(t*ν))) • U (π-t) (C (defect ν w d)))
  let K := ‖T‖*‖C‖*‖B (defect ν w d)‖ + δ*‖defect ν w d‖
  have hF (t : ℝ) : HasDerivAt F (v t) t :=
    (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (path_derivative hd hw ν t)
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) π) : ‖fderiv ℝ F t‖ ≤ K := by
    rw [← norm_deriv_eq_norm_fderiv,(hF t).deriv]
    unfold v
    rw [map_smul,norm_smul,norm_mul,Complex.norm_I,turn_unit,one_mul,one_mul]
    exact split_window hU hs
      (show π-t ∈ Icc (0:ℝ) π from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩) _
  have he := (convex_Icc (0:ℝ) π).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ ↦ (hF t).differentiableAt) hb
    (left_mem_Icc.mpr Real.pi_pos.le) (right_mem_Icc.mpr Real.pi_pos.le)
  rw [sub_zero,Real.norm_of_nonneg Real.pi_pos.le,mul_comm] at he
  exact he

theorem window_transport (hd : Degrees D U A) (hw : Windowed D C w d)
    (hU : ∀ t, ∀ x : E, ‖U t x‖ = ‖x‖)
    (h₀ : ∀ x, U 0 x = x) (hs : Separated U C B T δ) (ν : ℝ) :
    ‖T (C w) - factor ν • T (A (C w))‖ ≤
      π * (‖T‖*‖C‖*‖B (defect ν w d)‖ + δ*‖defect ν w d‖) := by
  have hp := path_bound hd hw hU hs ν
  rw [path,path,sub_self,h₀,zero_mul,neg_zero,turn_zero,one_smul,sub_zero,
    spectral_half hd,map_smul,map_smul] at hp
  rw [half_difference]
  exact hp

theorem duhamel (hd : Degrees D U A) (hw : Windowed D C w d)
    (hU : ∀ t, ∀ x : E, ‖U t x‖ = ‖x‖)
    (h₀ : ∀ x, U 0 x = x) (hs : Separated U C B T δ) (ν : ℝ) :
    ‖T w - factor ν • T (A w)‖ ≤
      ‖T (w-C w)‖ + π * (‖T‖*‖C‖*‖B (defect ν w d)‖ + δ*‖defect ν w d‖) +
        ‖T (A (w-C w))‖ := by
  have he : T w - factor ν • T (A w) =
      T (w-C w) + (T (C w) - factor ν • T (A (C w))) -
        factor ν • T (A (w-C w)) := by
    simp only [map_sub,smul_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,factor_norm,one_mul]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
    (window_transport hd hw hU h₀ hs ν))) le_rfl

#print axioms split_window
#print axioms path_bound
#print axioms window_transport
#print axioms duhamel

end Helmholtz.Instability.Sphere
end
