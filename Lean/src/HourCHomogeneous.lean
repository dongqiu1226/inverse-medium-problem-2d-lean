import HourCOrdinary
import HourCAmplitude

/-!
Normalize an arbitrary polynomial family by a real scalar at each
frequency. The ordinary calculus need only be supplied on bounded
symbol sets. All dependence on the polynomial degree is restored
afterwards by explicit homogeneity.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin Optics select)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p l m : ℕ} {h : LensData r p} {δ c : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)} {A : Op ℂ LocalOp}
    {M : Model ℂ} {bg : M.Background} {hc : 0 < c}
    {T U : Operators J Directions X} {v u : Window J → X}

theorem mixed_scalar {f : Full} (hf : ContDiff ℝ ∞ f) (s : ℝ) (α : Word) :
    mixed (s • f) α = s • mixed f α := by
  have hs : ContDiff ℝ ∞ (s • f) := contDiff_const.smul hf
  induction α with
  | nil => rfl
  | cons a α ih =>
    funext x
    have he := mixed_line hs a α x.1 x.2
    rw [ih] at he
    have hk := (mixed_line hf a α x.1 x.2).const_mul (s:ℂ)
    simp only [Pi.smul_apply,Complex.real_smul] at he ⊢
    exact he.unique hk

theorem jet_scalar {f : Full} (hf : ContDiff ℝ ∞ f) (s : ℝ) (α : Word)
    (x : Base) (j : ℕ) (η : ℝ) :
    iteratedDeriv j (fun y => mixed (s • f) α (x,y)) η =
      s • iteratedDeriv j (fun y => mixed f α (x,y)) η := by
  simp only [mixed_scalar hf,Pi.smul_apply,Complex.real_smul]
  exact constant_jet _ j (jet_local hf α j x η)

theorem OrderZero.scale (h : OrderZero M l T) (r : Window J → ℝ)
    (hr : ∀ w, |r w| * weight l 0 w ≤ weight m 0 w) :
    OrderZero M m (fun w => r w • T w) := by
  obtain ⟨ht,f,hf,hrd,hs,hfix⟩ := h
  refine ⟨?_,fun w => r w • f w,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨L,hL⟩ := ht w
    exact ⟨r w • L,by dsimp only; rw [← hL]; rfl⟩
  · intro w
    exact ⟨contDiff_const.smul (hf w).1,fun x hx => by
      simp only [Pi.smul_apply,(hf w).2 x hx,smul_zero]⟩
  · exact fun w => (hrd w).smul _
  · intro t
    obtain ⟨C,hC,h⟩ := hs t
    refine ⟨C,hC,h.mono ?_⟩
    intro w hw α ha j hj x η
    rw [jet_scalar (hf w).1,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hw α ha j hj x η) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr _) hC
  intro w α j
  obtain ⟨C,hC⟩ := hfix w α j
  refine ⟨‖r w‖*C,?_⟩
  intro x η
  rw [jet_scalar (hf w).1,norm_smul]
  exact mul_le_mul_of_nonneg_left (hC x η) (norm_nonneg _)


theorem lower_weight (l : ℕ) (w : Window J) :
    |(w.N^l)⁻¹| * weight l 0 w ≤ weight 0 0 w := by
  simp only [RealWindow.weight,pow_zero,div_one,abs_of_pos (inv_pos.mpr (pow_pos w.pos _)),
    inv_mul_cancel₀ (pow_pos w.pos _).ne',le_refl]

theorem raise_weight (l : ℕ) (w : Window J) :
    |w.N^l| * weight 0 0 w ≤ weight l 0 w := by
  simp only [RealWindow.weight,pow_zero,div_one,abs_of_pos (pow_pos w.pos _),mul_one,le_refl]

theorem normalized_order (h : OrderZero M l T) :
    OrderZero M 0 (fun w => (w.N^l)⁻¹ • T w) :=
  h.scale _ (lower_weight _)

theorem restored_order (h : OrderZero M 0 T) (l : ℕ) :
    OrderZero M l (fun w => w.N^l • T w) :=
  h.scale _ (raise_weight _)

def normalRows (l : ℕ) (f : Window J → Symbols M c) :=
  fun w => (w.N^l)⁻¹ • f w

theorem normal_size {f : Window J → Symbols M c} (hf : Size (diskJets M c) l 0 f) :
    Size (diskJets M c) 0 0 (normalRows l f) :=
  hf.scale _ (lower_weight _)

theorem restore_rows (l : ℕ) (f : Window J → Symbols M c) (w : Window J) :
    w.N^l • normalRows l f w = f w :=
  smul_inv_smul₀ (pow_pos w.pos _).ne' _

theorem restore_operator (bg : M.Background) (hc : 0 < c) (l : ℕ)
    (f : Window J → Symbols M c) (w : Window J) :
    w.N^l • quantize bg hc w (normalRows l f w) = quantize bg hc w (f w) := by
  rw [← map_smul,restore_rows]

theorem restore_composition (l m : ℕ) (T U : Operators J Directions X) (w : Window J) :
    w.N^(l+m) • (((w.N^l)⁻¹ • T w).comp ((w.N^m)⁻¹ • U w)) = (T w).comp (U w) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.smul_apply,LinearMap.comp_apply,map_smul,pow_add,smul_smul]
  have hn := w.pos
  rw [show w.N^l * w.N^m * ((w.N^m)⁻¹ * (w.N^l)⁻¹) = 1 by field_simp,one_smul]

#print axioms jet_scalar
#print axioms normalized_order
#print axioms restored_order
#print axioms restore_composition
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
