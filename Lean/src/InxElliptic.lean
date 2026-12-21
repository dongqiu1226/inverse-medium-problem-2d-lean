import InxDuhamel

/-!
TeX 2406–2423. The first-order elliptic input applies to all pairs
in the graph of D. Apply it to x=(D−ν)w and y=D x, derive the exact
factorization and compare the result to the local Helmholtz defect.
-/
noncomputable section
open scoped Real

namespace Helmholtz.Instability.Sphere
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {D : ℕ → Submodule ℂ E} {U : ℝ → E →L[ℂ] E}
  {A C B B' : E →L[ℂ] E} {T : E →L[ℂ] V} {w d e P : E} {δ : ℝ}

def eigen (j : ℕ) : ℂ := (((j:ℝ)+1/2:ℝ):ℂ)

def Graph (D : ℕ → Submodule ℂ E) (u v : E) : Prop :=
  ∃ a : ℕ → E, (∀ j, a j ∈ D j) ∧ HasSum a u ∧ HasSum (fun j ↦ eigen j • a j) v

theorem graph_defect (h : Graph D w d) (h' : Graph D d e) (ν : ℝ) :
    Graph D (defect ν w d) (defect ν d e) := by
  obtain ⟨a,ha,h₀,h₁⟩ := h
  obtain ⟨b,hb,h₂,h₃⟩ := h'
  refine ⟨fun j ↦ b j-(ν:ℂ) • a j,fun j ↦ (D j).sub_mem (hb j) ((D j).smul_mem _ (ha j)),
    h₂.sub (h₀.const_smul (ν:ℂ)),?_⟩
  have he := h₃.sub (h₁.const_smul (ν:ℂ))
  simpa only [Pi.sub_apply,Pi.smul_apply,smul_sub,smul_comm (ν:ℂ),defect] using he

def Elliptic (D : ℕ → Submodule ℂ E) (B B' : E →L[ℂ] E) (ν M ε : ℝ) :=
  ∀ x y, Graph D x y →
    ‖B x‖ ≤ M * ‖B' (y + (ν:ℂ) • x)‖ + ε*‖x‖

/-- P is the negative Laplace–Beltrami operator applied to w. -/
def SpectralSquare («λ₀» : ℝ) (w e P : E) :=
  e = (((«λ₀»^2:ℝ)⁻¹:ℝ):ℂ) • P + (1/4:ℂ) • w

def helmholtz (k : ℝ) (w P : E) := P - (k:ℂ)^2 • w

theorem factorize {«λ₀» : ℝ} (k : ℝ) (he : SpectralSquare «λ₀» w e P) :
    let ν := parameter «λ₀» k
    defect ν d e + (ν:ℂ) • defect ν w d =
      (((«λ₀»^2:ℝ)⁻¹:ℝ):ℂ) • helmholtz k w P := by
  have hν : (parameter «λ₀» k:ℂ)^2 =
      ((k:ℂ)/(«λ₀»:ℂ))^2+1/4 := by
    have hs := congrArg Complex.ofReal (parameter_square «λ₀» k)
    push_cast at hs
    exact hs
  have hu : (parameter «λ₀» k:ℂ)^2 =
      (((«λ₀»^2:ℝ)⁻¹:ℝ):ℂ)*(k:ℂ)^2+1/4 := by
    rw [hν,div_pow,div_eq_mul_inv,Complex.ofReal_inv,Complex.ofReal_pow,mul_comm]
  dsimp only
  rw [defect,defect,smul_sub,smul_smul,← pow_two,hu,he,helmholtz]
  module

theorem near_bound {«λ₀» k M ε : ℝ} (h : Graph D w d) (h' : Graph D d e)
    (he : SpectralSquare «λ₀» w e P)
    (hell : Elliptic D B B' (parameter «λ₀» k) M ε) :
    ‖B (defect (parameter «λ₀» k) w d)‖ ≤
      M*((«λ₀»^2)⁻¹ * ‖B' (helmholtz k w P)‖) + ε*‖defect (parameter «λ₀» k) w d‖ := by
  have hh := hell _ _ (graph_defect h h' (parameter «λ₀» k))
  rw [factorize k he,map_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hh
  exact hh

theorem half_estimate {«λ₀» k M ε : ℝ} (h : Graph D w d) (h' : Graph D d e)
    (he : SpectralSquare «λ₀» w e P)
    (hell : Elliptic D B B' (parameter «λ₀» k) M ε)
    (hd : Degrees D U A) (hw : Windowed D C w d)
    (hU : ∀ t, ∀ x : E, ‖U t x‖ = ‖x‖)
    (h₀ : ∀ x, U 0 x = x) (hs : Separated U C B T δ) :
    ‖T w - halfPhase «λ₀» k • T (A w)‖ ≤
      ‖T (w-C w)‖ +
      π * (‖T‖*‖C‖*(M*((«λ₀»^2)⁻¹ * ‖B' (helmholtz k w P)‖) +
        ε*‖defect (parameter «λ₀» k) w d‖) + δ*‖defect (parameter «λ₀» k) w d‖) +
        ‖T (A (w-C w))‖ := by
  refine (duhamel hd hw hU h₀ hs (parameter «λ₀» k)).trans ?_
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (near_bound h h' he hell)
      (by positivity)) le_rfl) Real.pi_pos.le)) le_rfl

#print axioms graph_defect
#print axioms factorize
#print axioms near_bound
#print axioms half_estimate

end Helmholtz.Instability.Sphere
end
