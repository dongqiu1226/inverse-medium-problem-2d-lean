import CnTraceInequality

/-!
Appendix A, lines 2660–2676. Fourier variables use cycles and Lebesgue measure. The three independent classical inputs are inversion on the line, Plancherel on the line and partial Fourier regularity of a compactly supported smooth function. They make no assertion about restriction to a graph.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

abbrev Frame := Plane ≃ₗᵢ[ℝ] Plane

def point (O : Frame) (x y : ℝ) := O (pair x y)
def foot (O : Frame) (p : Plane) := O.symm p 0
def height (O : Frame) (p : Plane) := O.symm p 1
def character (t : ℝ) := Complex.exp (-Complex.I * ((2*π*t : ℝ) : ℂ))
def transform (f : ℝ → ℂ) (ξ : ℝ) := ∫ x : ℝ, character (x*ξ)*f x
def slice (O : Frame) (f : Fn) (x y : ℝ) : ℂ := f (point O x y)
def vertical (O : Frame) (f : Fn) (x η : ℝ) := transform (slice O f x) η
def total (O : Frame) (f : Fn) (ξ η : ℝ) :=
  transform (fun x => vertical O f x η) ξ
def test (f : Fn) := ContDiff ℝ ∞ f ∧ HasCompactSupport f

def Inversion : Prop :=
  ∀ f : ℝ → ℂ, Continuous f → Integrable f → Integrable (transform f) →
    ∀ y, f y = ∫ η, character (-(y*η))*transform f η

def Plancherel : Prop :=
  ∀ f : ℝ → ℂ, Continuous f → Integrable f → Integrable (fun x => ‖f x‖^2) →
    Integrable (fun ξ => ‖transform f ξ‖^2) ∧
      (∫ x, ‖f x‖^2) = ∫ ξ, ‖transform f ξ‖^2

def Rapid (v : ℝ → ℝ → ℂ) :=
  Continuous (Function.uncurry v) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x η : ℝ, (1+x^2)*(1+η^2)*‖v x η‖ ≤ C

def PartialSchwartz : Prop :=
  ∀ f : Fn, test f → ∀ O : Frame, Rapid (vertical O f)

def decay (x : ℝ) := (1+x^2)⁻¹
def density (v : ℝ → ℝ → ℂ) (ε x η : ℝ) := weight ε η * ‖v x η‖^2
def envelope (v : ℝ → ℝ → ℂ) (ε x : ℝ) := ∫ η, density v ε x η

theorem point_back (O : Frame) (p : Plane) : point O (foot O p) (height O p) = p := by
  rw [point,foot,height,pair_coordinates,O.apply_symm_apply]

theorem char_norm (t : ℝ) : ‖character t‖ = 1 := by
  simp [character,Complex.norm_exp]

theorem point_norm (O : Frame) (x y : ℝ) : ‖point O x y‖^2 = x^2+y^2 := by
  rw [point,O.norm_map,← real_inner_self_eq_norm_sq,pair_formula]
  have he (i j : Fin 2) : basis i j = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [basis]
  simp only [pair,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,he]
  norm_num
  <;> ring

theorem slice_reg {f : Fn} (h : test f) (O : Frame) (x : ℝ) :
    Continuous (slice O f x) ∧ Integrable (slice O f x) := by
  have hp : Continuous (fun y => point O x y) :=
    O.continuous.comp (by unfold pair; fun_prop)
  have hc : Continuous (slice O f x) := Complex.continuous_ofReal.comp (h.1.continuous.comp hp)
  refine ⟨hc,hc.integrable_of_hasCompactSupport ?_⟩
  obtain ⟨R,hR⟩ := h.2.isBounded.subset_closedBall (0:Plane)
  refine (isCompact_closedBall (0:ℝ) R).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ Metric.isClosed_closedBall)
  intro y hy
  have hn : point O x y ∈ Function.support f := by
    intro he
    exact hy (by simp only [slice,he,Complex.ofReal_zero])
  have hh := hR (subset_closure hn)
  rw [Metric.mem_closedBall,dist_zero_right] at hh
  rw [Metric.mem_closedBall,dist_zero_right]
  apply le_trans _ hh
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [point_norm,Real.norm_eq_abs,sq_abs]
  linarith [sq_nonneg x]

theorem decay_pos (x : ℝ) : 0 < decay x := by unfold decay; positivity

theorem decay_le (x : ℝ) : decay x ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [sq_nonneg x] : 1 ≤ 1+x^2)

open Real in
theorem decay_integrable : Integrable decay := by
  exact integrable_inv_one_add_sq

theorem weight_le {ε : ℝ} (he : ε ≤ 1) (y : ℝ) : weight ε y ≤ 2*(1+y^2) := by
  have hp : ε*|y| ≤ |y| := mul_le_of_le_one_left (abs_nonneg _) he
  calc
    _ ≤ (1+|y|)*(1+|y|) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (1-|y|),sq_abs y]

variable {v : ℝ → ℝ → ℂ} {ε : ℝ}

theorem Rapid.bound (h : Rapid v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x η : ℝ, ‖v x η‖ ≤ C*decay x*decay η ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖density v ε x η‖ ≤ 2*C^2*decay x*decay η := by
  obtain ⟨C,hC,hu⟩ := h.2
  refine ⟨C,hC,?_⟩
  intro x η
  have hd : ‖v x η‖ ≤ C*decay x*decay η := by
    unfold decay
    field_simp
    <;> nlinarith only [hu x η]
  refine ⟨hd,?_⟩
  intro ε hε he
  have hi := decay_pos x
  have hj := decay_pos η
  rw [density,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos hε _).le (sq_nonneg _))]
  calc
    _ ≤ 2*(1+η^2)*(C*decay x*decay η)^2 :=
      mul_le_mul (weight_le he η) (pow_le_pow_left₀ (norm_nonneg _) hd 2)
        (sq_nonneg _) (by positivity)
    _ = 2*C^2*decay x*decay η*decay x := by unfold decay; field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (decay_le x)

#print axioms point_back
#print axioms char_norm
#print axioms point_norm
#print axioms slice_reg
#print axioms decay_pos
#print axioms decay_le
#print axioms decay_integrable
#print axioms weight_le
#print axioms Rapid.bound

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
