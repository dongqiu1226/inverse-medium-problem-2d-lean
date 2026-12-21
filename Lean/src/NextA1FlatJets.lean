import NextA1FlatFourier

/-! A physical cutoff permits two integrations by parts even when
both weak derivatives are only represented by local L² functions. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Flat
open Set Filter MeasureTheory FourierTransform
open scoped Real ContDiff Topology
open Helmholtz.Direct.Comparison

variable {r R C h : ℝ} {u v w F D G : Signal} {i : Fin 2}

structure Component (F v D G : Signal) (i : Fin 2) (r : ℝ) : Prop where
  same : SameDisk r v D
  first : ∀ᵐ ξ : Plane, (𝓕 D : Signal) ξ = -phase i ξ * (𝓕 F : Signal) ξ
  second : ∀ᵐ ξ : Plane, (𝓕 G : Signal) ξ = phase i ξ ^ 2 * (𝓕 F : Signal) ξ

theorem Bump.component (b : Bump r R C) (hF : Mapped b.f u F)
    (hx : WeakPartial R i u v) (hy : WeakPartial R i v w) :
    ∃ D G : Signal, Component F v D G i r ∧
      ‖G‖ ≤ C * (‖u‖ + 2*‖v‖ + ‖w‖) := by
  have ha := dx_here b.test i
  obtain ⟨P,hP,hp⟩ := multiply ha (b.first i) u
  obtain ⟨Q,hQ,hq⟩ := multiply b.test b.base v
  obtain ⟨A,hA,h₁⟩ := multiply (dx_here ha i) (b.second i) u
  obtain ⟨B,hB,h₂⟩ := multiply ha (b.first i) v
  obtain ⟨E,hE,h₃⟩ := multiply b.test b.base w
  have h₄ := weak_fourier hx b.test hF hP hQ
  refine ⟨P+Q,(A+B)+(B+E),⟨?_,h₄,?_⟩,?_⟩
  · filter_upwards [hP,hQ,Lp.coeFn_add P Q] with x hx hy hz ht
    rw [hz,Pi.add_apply,hx,hy,b.dx_zero i x ht,b.flat x ht.le,zero_mul,one_mul,zero_add]
  · have h₅ := weak_fourier hx ha hP hA hB
    have h₆ := weak_fourier hy b.test hQ hB hE
    have linear (u v : Signal) : (𝓕 (u+v) : Signal) = 𝓕 u + 𝓕 v :=
      map_add (Lp.fourierTransformₗᵢ Plane ℂ) _ _
    rw [linear P Q] at h₄
    rw [linear (A+B) (B+E)]
    filter_upwards [h₄,h₅,h₆,Lp.coeFn_add (𝓕 P) (𝓕 Q),
      Lp.coeFn_add (𝓕 (A+B)) (𝓕 (B+E))] with ξ hf hl hr he hd
    rw [he,Pi.add_apply] at hf
    rw [hd,Pi.add_apply,hl,hr,← mul_add,hf]
    ring
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  exact (add_le_add (add_le_add h₁ h₂) (add_le_add h₂ h₃)).trans_eq (by ring)

theorem phase_square (i : Fin 2) (ξ : Plane) :
    phase i ξ ^ 2 = -(((2*π*ξ i)^2:ℝ):ℂ) := by
  rw [phase,planeExponent_axis,mul_pow,neg_sq,Complex.I_sq]
  simp [PiLp.smul_apply,smul_eq_mul]

theorem Component.interpolate (hd : Component F v D G i r) (hh : 0 < h) :
    h * ‖D‖ ≤ ‖F‖ + h^2*‖G‖ := by
  have he : ‖(h:ℂ) • (𝓕 D : Signal)‖ ≤
      ‖(𝓕 F : Signal) - ((h:ℂ)^2) • (𝓕 G : Signal)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hd.first,hd.second,Lp.coeFn_smul (h:ℂ) (𝓕 D),
      Lp.coeFn_smul ((h:ℂ)^2) (𝓕 G),
      Lp.coeFn_sub (𝓕 F) (((h:ℂ)^2) • (𝓕 G))] with ξ hx hy hz ht hu
    let a := h * (2*π*ξ i)
    have hc (z : ℂ) : z - (h:ℂ)^2 * (-(((2*π*ξ i)^2:ℝ):ℂ)*z) = ((1+a^2:ℝ):ℂ)*z := by
      unfold a
      push_cast
      ring
    rw [hz,hu,Pi.smul_apply,Pi.sub_apply,ht,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      hx,hy,phase_square,hc,← mul_assoc,norm_mul _ ((𝓕 F : Signal) ξ),
      norm_mul _ ((𝓕 F : Signal) ξ)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [norm_mul,norm_neg,phase,planeExponent_axis,Complex.norm_I,one_mul,
      Complex.norm_real,PiLp.smul_apply,smul_eq_mul,
      Real.norm_of_nonneg (show 0 ≤ 1+a^2 by positivity)]
    simp only [Real.norm_eq_abs,← abs_mul]
    change |a| ≤ 1+a^2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1)]
  have hb := he.trans (norm_sub_le _ _)
  simpa only [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh.le,
    Lp.norm_fourier_eq] using hb

end Helmholtz.Nontrapping.ShellGain.Arc.Flat
end
