import PairedProfiles

/- Section 5.9. The normalization uses the arclength product
measure. The exceptional pairs are estimated by the diameter
of the unit circle. The local distance bound is used on the complement
only. An upper integral avoids hidden measurability assumptions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

open Virial
open scoped ENNReal

def arcSquare : Set (ℝ × ℝ) := {uv | canonical (1/3) uv}

theorem arcSquare_eq : arcSquare =
    Icc (0:ℝ) (2*Real.pi/3) ×ˢ Icc (0:ℝ) (2*Real.pi/3) := by
  ext uv
  simp only [arcSquare,mem_ofPred_eq,canonical,mem_prod,mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem arcSquare_volume : volume arcSquare = ENNReal.ofReal ((2*Real.pi/3)^2) := by
  rw [arcSquare_eq,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    sub_zero,← ENNReal.ofReal_mul (by positivity),sq]

def phase (u : ℝ) : ℂ := Complex.exp ((u:ℂ)*Complex.I)

theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 := by simp [phase,Complex.norm_exp]

theorem phase_deriv (u : ℝ) :
    HasDerivAt phase (phase u*Complex.I) u := by
  have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 u := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x := u)).hasDerivAt
  unfold phase
  simpa only [one_mul,mul_one] using! (h.mul_const Complex.I).cexp

theorem phase_change (x y : ℝ) : ‖phase x-phase y‖ ≤ |x-y| := by
  have hd (z : ℝ) (_ : z ∈ (univ : Set ℝ)) : DifferentiableAt ℝ phase z :=
    (phase_deriv z).differentiableAt
  have hb (z : ℝ) (_ : z ∈ (univ : Set ℝ)) : ‖deriv phase z‖ ≤ 1 := by
    rw [(phase_deriv z).deriv,norm_mul,phase_norm,Complex.norm_I,one_mul]
  have hv := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    hd hb (mem_univ y) (mem_univ x)
  simpa only [one_mul,Real.norm_eq_abs] using hv

def phaseGap (f : Plane → ℝ) (a k : ℝ) (uv : ℝ × ℝ) :=
  let z := circlePoint (1/3) uv.1
  let w := circlePoint (1/3) uv.2
  phase (k*transit f a z w) - phase (k*transit f (-a) z w)

def phaseEnergy (f : Plane → ℝ) (a k : ℝ) : ℝ≥0∞ :=
  ∫⁻ uv in arcSquare, ENNReal.ofReal (‖phaseGap f a k uv‖^2)

theorem phase_diameter (f : Plane → ℝ) (a k : ℝ) (uv : ℝ × ℝ) :
    ‖phaseGap f a k uv‖ ≤ 2 := by
  unfold phaseGap
  apply (norm_sub_le _ _).trans
  rw [phase_norm,phase_norm]
  norm_num

theorem phase_bound {f : Plane → ℝ} {a k L : ℝ} {uv : ℝ × ℝ}
    (h : let z := circlePoint (1/3) uv.1
         let w := circlePoint (1/3) uv.2
         |transit f a z w - transit f (-a) z w| ≤ L) :
    ‖phaseGap f a k uv‖ ≤ |k| * L := by
  unfold phaseGap
  apply (phase_change _ _).trans
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem square_exception {g : ℝ × ℝ → ℂ} {E : Set (ℝ × ℝ)} {A D : ℝ}
    (hm : MeasurableSet E) (hv : volume E ≤ ENNReal.ofReal A)
    (ha : 0 ≤ A) (h : ∀ uv, ‖g uv‖ ≤ 2)
    (he : ∀ uv ∈ arcSquare, uv ∉ E → ‖g uv‖ ≤ D) :
    (∫⁻ uv in arcSquare, ENNReal.ofReal (‖g uv‖^2)) ≤
      ENNReal.ofReal (4*A + D^2*(2*Real.pi/3)^2) := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict arcSquare
  let F := E.indicator (fun _ => ENNReal.ofReal 4)
  have hF : Measurable F := measurable_const.indicator hm
  have h₀ : ∀ᵐ uv ∂μ, ENNReal.ofReal (‖g uv‖^2) ≤ F uv + ENNReal.ofReal (D^2) := by
    have hsq : MeasurableSet arcSquare := by rw [arcSquare_eq]; exact measurableSet_Icc.prod measurableSet_Icc
    filter_upwards [ae_restrict_mem (μ := volume) hsq] with uv hu
    by_cases hj : uv ∈ E
    · have hh : ‖g uv‖^2 ≤ 4 := by
        nlinarith [h uv,norm_nonneg (g uv)]
      have hi : F uv = ENNReal.ofReal 4 := indicator_of_mem hj _
      rw [hi]
      exact (ENNReal.ofReal_le_ofReal hh).trans le_self_add
    have hi : F uv = 0 := indicator_of_notMem hj _
    rw [hi,zero_add]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (he uv hu hj) _)
  apply (lintegral_mono_ae h₀).trans
  rw [lintegral_add_left hF,lintegral_const]
  have h₁ : (∫⁻ uv, F uv ∂μ) = ENNReal.ofReal 4 * μ E := by
    rw [show F = E.indicator (fun _ => ENNReal.ofReal 4) from rfl,lintegral_indicator hm,
      setLIntegral_const]
  have h₂ : μ E ≤ ENNReal.ofReal A :=
    (Measure.restrict_le_self E).trans hv
  have h₃ : μ univ = ENNReal.ofReal ((2*Real.pi/3)^2) := by
    rw [show μ = volume.restrict arcSquare from rfl,Measure.restrict_apply_univ,arcSquare_volume]
  rw [h₁,h₃,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_mul (sq_nonneg D)]
  exact add_le_add (by gcongr) le_rfl

#print axioms arcSquare_eq
#print axioms arcSquare_volume
#print axioms phase_norm
#print axioms phase_deriv
#print axioms phase_change
#print axioms phase_diameter
#print axioms phase_bound
#print axioms square_exception
end Helmholtz.Concentration.Lines.Endpoint
end
