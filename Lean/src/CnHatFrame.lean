import CnAxisCoordinates

/-!
Lemma 2.1, Appendix A lines 2661–2677 and line 664. Relate the two real Fourier transforms in a moving frame to the unitary plane transform, including frequency scaling and normalization.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace


def lifted (f : Fn) : Plane → ℂ := fun x ↦ (f x : ℂ)

def waveValue (f : Fn) (ξ x : Plane) : ℂ :=
  Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * lifted f x

variable {f : Fn}

theorem wave_norm (f : Fn) (ξ x : Plane) : ‖waveValue f ξ x‖ = ‖f x‖ := by
  simp [waveValue,lifted,norm_mul,Complex.norm_exp]

theorem wave_fixed (hf : Continuous f) (ξ : Plane) : Continuous (waveValue f ξ) := by
  unfold waveValue lifted
  exact (show Continuous (fun x : Plane => Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))) by fun_prop).mul
    (Complex.continuous_ofReal.comp hf)

theorem wave_frequency (f : Fn) (x : Plane) : Continuous (fun ξ ↦ waveValue f ξ x) := by
  unfold waveValue
  fun_prop

theorem wave_integrable (hf : Continuous f) (hi : Integrable f) (ξ : Plane) :
    Integrable (waveValue f ξ) :=
  hi.norm.mono' (wave_fixed hf ξ).aestronglyMeasurable
    (Eventually.of_forall (fun x ↦ (wave_norm f ξ x).le))

theorem plane_hat_cont (hf : Continuous f) (hi : Integrable f) :
    Continuous (hat (lifted f)) := by
  change Continuous (fun ξ ↦ ((2*π:ℝ):ℂ)⁻¹ * ∫ x, waveValue f ξ x)
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro ξ
  exact tendsto_integral_filter_of_dominated_convergence (F := waveValue f) (f := waveValue f ξ) (fun x ↦ ‖f x‖)
    (Eventually.of_forall fun η ↦ (wave_fixed hf η).aestronglyMeasurable)
    (Eventually.of_forall fun η ↦ Eventually.of_forall fun x ↦ (wave_norm f η x).le)
    hi.norm (Eventually.of_forall fun x ↦ (wave_frequency f x).tendsto ξ)

theorem axes_inner (O : Frame) (x y ξ η : ℝ) :
    inner ℝ (point O x y) (point O ξ η) = x*ξ+y*η := by
  simp only [point,O.inner_map_map,pair_formula,pair_zero,pair_one]

theorem split_wave (f : Fn) (O : Frame) (x y ξ η : ℝ) :
    waveValue f ((2*π) • point O ξ η) (point O x y) =
      character (x*ξ) * (character (y*η) * slice O f x y) := by
  rw [waveValue,real_inner_smul_right,axes_inner,← mul_assoc,character,character,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem total_hat (hf : Continuous f) (hi : Integrable f) (O : Frame) (ξ η : ℝ) :
    total O f ξ η = ((2*π:ℝ):ℂ)*hat (lifted f) ((2*π) • point O ξ η) := by
  have hc : ((2*π:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*π:ℝ) ≠ 0)
  let k := (2*π) • point O ξ η
  have he := axes_integral O (waveValue f k)
  rw [integral_prod _ (axes_integrable O (wave_integrable hf hi k))] at he
  rw [hat,mul_inv_cancel_left₀ hc]
  change total O f ξ η = ∫ x, waveValue f k x
  rw [← he]
  unfold k
  simp only [split_wave,integral_const_mul,total,vertical,transform]

theorem total_cont (hf : Continuous f) (hi : Integrable f) (O : Frame) :
    Continuous (fun p : ℝ × ℝ ↦ total O f p.2 p.1) := by
  have hp : Continuous (fun p : ℝ × ℝ ↦ point O p.2 p.1) :=
    O.continuous.comp (by unfold pair; fun_prop)
  simp_rw [total_hat hf hi]
  exact continuous_const.mul ((plane_hat_cont hf hi).comp (hp.const_smul (2*π)))

#print axioms wave_norm
#print axioms wave_fixed
#print axioms wave_frequency
#print axioms wave_integrable
#print axioms plane_hat_cont
#print axioms axes_inner
#print axioms split_wave
#print axioms total_hat
#print axioms total_cont

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
