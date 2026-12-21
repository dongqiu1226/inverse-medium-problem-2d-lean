import Helmholtz.P1S5AngularSum

/-!
Class C. Lemma 5.9, source/main.tex 3051–3059, 3082–3103.
Construct the projections as continuous functions on the actual circle.
The coefficient functional is continuous in the uniform norm. This gives
its value on a series without assuming a coefficient extraction rule.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
open scoped Classical
set_option maxHeartbeats 1200000

local instance : Fact (0 < 2*π) := ⟨by positivity⟩

abbrev Angle := AddCircle (2*π)
abbrev Wave := C(Angle,ℂ)

def coefficient (l : ℤ) : Wave →ₗ[ℂ] ℂ where
  toFun f := fourierCoeff f l
  map_add' := by
    intro f g
    have hf : Integrable (⇑f) haarAddCircle := f.continuous.integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
    have hg : Integrable (⇑g) haarAddCircle := g.continuous.integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
    exact congrFun (fourierCoeff.add hf hg) l
  map_smul' := by
    intro a f
    exact fourierCoeff.const_smul _ _ _

theorem coefficient_bound (l : ℤ) (f : Wave) : ‖coefficient l f‖ ≤ 1*‖f‖ := by
  change ‖∫ t : Angle, fourier (-l) t • f t ∂haarAddCircle‖ ≤ _
  refine (norm_integral_le_of_norm_le (integrable_const ‖f‖) ?_).trans ?_
  · filter_upwards with t
    rw [norm_smul,fourier_apply,Circle.norm_coe,one_mul]
    exact f.norm_coe_le_norm t
  simp

def extract (l : ℤ) := (coefficient l).mkContinuous 1 (coefficient_bound l)

def series (a : ℤ → ℂ) (σ : Bool) (n : ℕ) : Wave :=
  a (mode σ n) • fourier (mode σ n)

def proj (a : ℤ → ℂ) (σ : Bool) : Wave := ∑' n, series a σ n

theorem series_norm (a : ℤ → ℂ) (σ : Bool) (n : ℕ) :
    ‖series a σ n‖ = ‖a (mode σ n)‖ := by
  rw [series,norm_smul,fourier_norm,mul_one]

theorem proj_summable {a : ℤ → ℂ} {σ : Bool}
    (hs : Summable (fun n => ‖a (mode σ n)‖)) : Summable (series a σ) := by
  apply Summable.of_norm
  simp_rw [series_norm]
  exact hs

theorem proj_norm {a : ℤ → ℂ} {σ : Bool}
    (hs : Summable (fun n => ‖a (mode σ n)‖)) :
    ‖proj a σ‖ ≤ ∑' n, ‖a (mode σ n)‖ := by
  unfold proj
  have hh : Summable (fun n => ‖series a σ n‖) := by simpa only [series_norm] using hs
  refine (norm_tsum_le_tsum_norm hh).trans_eq ?_
  simp_rw [series_norm]

theorem series_coeff (a : ℤ → ℂ) (σ : Bool) (n : ℕ) (l : ℤ) :
    extract l (series a σ n) = if l = mode σ n then a (mode σ n) else 0 := by
  change fourierCoeff (a (mode σ n) • (⇑(fourier (T := 2*π) (mode σ n)))) l = _
  rw [fourierCoeff.const_smul,fourierCoeff_fourier]
  by_cases he : l = mode σ n <;> simp [he]

theorem proj_coeff {a : ℤ → ℂ} {σ : Bool}
    (hs : Summable (fun n => ‖a (mode σ n)‖)) (l : ℤ) :
    fourierCoeff (proj a σ) l = if l ∈ Set.range (mode σ) then a l else 0 := by
  classical
  change extract l (∑' n, series a σ n) = _
  rw [(extract l).map_tsum (proj_summable hs)]
  simp_rw [series_coeff]
  split
  · rename_i he
    obtain ⟨n,rfl⟩ := he
    rw [tsum_eq_single n]
    · simp
    intro m hm
    exact if_neg (fun h => hm ((mode_inj σ h).symm))
  rename_i he
  have hz (n : ℕ) : l ≠ mode σ n := fun h => he ⟨n,h.symm⟩
  simp [hz]

#print axioms coefficient_bound
#print axioms series_norm
#print axioms proj_summable
#print axioms proj_norm
#print axioms series_coeff
#print axioms proj_coeff
end Helmholtz.P1S5Angular
end
