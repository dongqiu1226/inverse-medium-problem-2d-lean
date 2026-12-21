import CnArcCut

/-!
Appendix A, lines 2747–2755. Convert a uniform trace majorant to the weighted Gaussian square integral on a shrinking time slice. The speed cancels before the limit in the smoothing scale.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {m : Fn} {I : Set ℝ} {Y : Family} {P : ℝ → ℝ} {ρ C D t a b B : ℝ}

theorem axis_speed (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D) (hm : Bounds m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) (hab : a ≤ b)
    (hv : lengthMap (Evolution.direction m P Y t) b - lengthMap (Evolution.direction m P Y t) a ≤ 1/2) :
    ∃ O : Frame, ∀ s ∈ Icc a b, width P t/(2*C) ≤ projection O (tangent Y t s) := by
  let d := Evolution.direction m P Y t
  have hd := dir_regular hs hc h g ht
  have hu := unit_dir hc g ht
  have hp := g.positive t ht
  have hw : 0 < width P t := mul_pos (by norm_num) hp
  have hC := hm.cp
  refine ⟨rotation (d a) (hu a),?_⟩
  intro s hₛ
  rw [rotation_first]
  have ha : 1/2 ≤ inner ℝ (d a) (d s) := axis_angle hd hu hab hv s hₛ
  have hn : 0 < Evolution.normalize m P Y t s :=
    div_pos (Real.exp_pos _) (mul_pos (by norm_num) hp)
  have he := hu s
  rw [Evolution.direction,norm_smul,Real.norm_eq_abs,abs_of_pos hn] at he
  have he' : tangent Y t s = ‖tangent Y t s‖ • d s := by
    change tangent Y t s = _ • (Evolution.normalize m P Y t s • tangent Y t s)
    rw [smul_smul,mul_comm,he,one_smul]
  calc
    _ = (width P t/C)*(1/2) := by ring
    _ ≤ ‖tangent Y t s‖ * inner ℝ (d a) (d s) :=
      mul_le_mul (metric_speed hm g ht s).1 ha (by norm_num) (norm_nonneg _)
    _ = _ := by rw [← real_inner_smul_right,← he']

theorem arc_square {F : Fn} {Z : ℝ → ℝ} {w : ℝ} {O : Frame}
    {X V : ℝ → Plane} (hF : Supported F B)
    (hc : 0 < C) (hw : 0 < w) (hz : Continuous Z)
    (hx : Continuous X) (hv : Continuous V) (hd : ∀ u, HasDerivAt X (V u) u)
    (hk : ∀ u, |Z u| ≤ C*F (X u)) (hab : a ≤ b)
    (hp : ∀ u ∈ Icc a b, w/(2*C) ≤ projection O (V u)) :
    (∫ u in a..b, w*(Z u)^2) ≤ (2*C^3)*B := by
  obtain ⟨g,hg,hi,hn,hm,hu⟩ := hF O
  have h₁ := (projection O).continuous.comp hx
  have h₂ := (projection O).continuous.comp hv
  have h₃ : 0 < w/(2*C) := by positivity
  have h₄ := through_axis hg hi hn hab h₃ h₁ h₂
    (fun u _ ↦ (projection O).hasFDerivAt.comp_hasDerivAt u (hd u)) hp
  have h₅ := h₄.trans (div_le_div_of_nonneg_right hm h₃.le)
  have he (s : ℝ) (_ : s ∈ Icc a b) : w*(Z s)^2 ≤ w*C^2*g (projection O (X s)) := by
    rw [projection_eq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hw.le
    have h₆ := pow_le_pow_left₀ (abs_nonneg _) (hk s) 2
    rw [sq_abs,mul_pow] at h₆
    exact h₆.trans (mul_le_mul_of_nonneg_left (hu _) (sq_nonneg _))
  have h₆ := (hg.comp h₁).intervalIntegrable (μ := volume) a b
  refine (intervalIntegral.integral_mono_on hab
    (((hz.pow 2).intervalIntegrable _ _).const_mul w) (h₆.const_mul _) he).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ w*C^2)).trans_eq ?_
  field_simp
  <;> ring

theorem slice_square {F : Fn} {Z : ℝ → ℝ} {N : ℕ} (hF : Supported F B)
    (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D) (hm : Bounds m C)
    (hf : flatOutside m ρ) (hρ : 0 < ρ) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (ht : 0 ≤ t) (hi : Icc 0 t ⊆ I)
    (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ) (hp : P t ≤ π*ρ)
    (hk : ∀ u, 0 < curvature m P Y t u) (hz : Continuous Z)
    (he : ∀ u, |Z u| ≤ C*F (Y t u)) (hN : variationCap C ρ ≤ 2^N/2) :
    mass (width P t) Z ≤ 2^N*((2*C^3)*B) := by
  have hu := hi (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  have hw : 0 < width P t := mul_pos (by norm_num) (g.positive _ hu)
  have hd := dir_regular hs hc h g hu
  have hx := (h.embedded _ hu).smooth
  have hv := (hd.continuous_deriv (by simp)).norm
  have h₀ := turn_bound hs hc hm hf hρ h g ht hi hY hP hp hk
  rw [integral_prim hv] at h₀
  refine cut_add (prim_cont hv) (length_mono hd) (continuous_const.mul (hz.pow 2))
    ?_ N zero_le_one (h₀.trans hN)
  intro a b hab hc'
  obtain ⟨O,hO⟩ := axis_speed hs hc hm h g hu hab hc'
  exact arc_square hF hm.cp hw hz hx.continuous (hx.continuous_deriv (by simp))
    (h.along hu) he hab hO

#print axioms axis_speed
#print axioms arc_square
#print axioms slice_square

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
