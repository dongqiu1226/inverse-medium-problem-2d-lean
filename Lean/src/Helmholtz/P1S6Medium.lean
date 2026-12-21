import Helmholtz.P1S6EmissionSource
import Helmholtz.P1S6Pointwise
import Helmholtz.P1S6Background

/-! Lemma 6.3, lines 2513–2555. Class C. Physical multiplication operators and a fixed compact source cutoff. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

open P1Flow P1Flow.Model
variable (μ) (p : C(Ω,ℂ)) (M : Model ℂ)

def shading : C(Ω,ℂ) :=
  ⟨fun y => (↑(max 0 (min 1 (2-2*‖p y‖))) : ℂ), by fun_prop⟩

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem shade_support : supported p (shading p) := by
  constructor
  · intro y
    change ‖(↑(max 0 (min 1 (2-2*‖p y‖))) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · intro y hy
    by_contra! hx
    apply hy
    change (↑(max 0 (min 1 (2-2*‖p y‖))) : ℂ) = 0
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)),Complex.ofReal_zero]

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem shade_value {y : Ω} (h : ‖p y‖ ≤ 1/2) : shading p y = 1 := by
  change (↑(max 0 (min 1 (2-2*‖p y‖))) : ℂ) = 1
  rw [min_eq_left (by linarith),max_eq_right zero_le_one,Complex.ofReal_one]

def baseValue : C(Ω,ℂ) :=
  ⟨fun y => (M.r (p y) : ℂ), Complex.continuous_ofReal.comp (M.sr.continuous.comp p.continuous)⟩

def waveValue (N : ℝ) : C(Ω,ℂ) :=
  ⟨fun y => (M.Q N (p y) : ℂ), Complex.continuous_ofReal.comp ((M.sq N).continuous.comp p.continuous)⟩

def baseOp := pointwise μ (baseValue p M)

def waveOp (N : ℝ) := pointwise μ (waveValue p M N)

theorem self_base : (baseOp μ p M)† = baseOp μ p M :=
  pointwise_symm μ _ (fun _ => Complex.conj_ofReal _)

theorem self_wave (N : ℝ) : (waveOp μ p M N)† = waveOp μ p M N :=
  pointwise_symm μ _ (fun _ => Complex.conj_ofReal _)

theorem shade_preserves (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (N u : ℝ) (v : Waves μ) :
    pointwise μ (shading p) ((baseOp μ p M + u • waveOp μ p M N) v) =
      (baseOp μ p M + u • waveOp μ p M N) v := by
  have hb' : ∀ y, shading p y * baseValue p M y = baseValue p M y := by
    intro y
    change shading p y * (M.r (p y) : ℂ) = (M.r (p y) : ℂ)
    by_cases h : M.r (p y) = 0
    · simp [h]
    rw [shade_value p (hb _ h),one_mul]
  have hq : ∀ y, shading p y * waveValue p M N y = waveValue p M N y := by
    intro y
    change shading p y * (M.Q N (p y) : ℂ) = (M.Q N (p y) : ℂ)
    by_cases h : p y ∈ tsupport M.χ
    · rw [shade_value p (bg.inside (p y) h).1,one_mul]
    simp [(M.q_locally_zero h N).1]
  rw [add_apply,smul_apply,map_add,map_smul_of_tower]
  unfold baseOp waveOp
  rw [pointwise_fix μ _ hb', pointwise_fix μ _ hq]

#print axioms shade_support
#print axioms shade_value
#print axioms self_base
#print axioms self_wave
#print axioms shade_preserves
end Helmholtz.Instability.P1HS

