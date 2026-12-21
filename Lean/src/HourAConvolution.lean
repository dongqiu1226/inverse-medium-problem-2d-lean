import HourDObserved
import HourAData

/-!
Proposition 4.1. Filter the full Hilbert-valued row. A single
unit-scale Schwartz kernel acts on every column of the synthesis
operator. Its Fourier support is computed before selecting any L²
representatives.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.P1S5Kernel (direction)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled posPhase)
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.HourD (direct_cyclic)
open scoped ComplexConjugate SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {r : Plane → E} {f : Plane → ℂ} {D h B : ℝ}

def average (K : 𝓢(Plane,ℂ)) (h : ℝ) (r : Plane → E) (x : Plane) :=
  ∫ z, K z • r (x+(-h) • z)

def size (K : 𝓢(Plane,ℂ)) := ∫ z, ‖K z‖

theorem size_nn (K : 𝓢(Plane,ℂ)) : 0 ≤ size K := integral_nonneg (fun _ => norm_nonneg _)

theorem average_joint (K : 𝓢(Plane,ℂ)) (h : ℝ) (hc : Continuous r) (hi : Integrable r) :
    Integrable (fun z : Plane × Plane => K z.1 • r (z.2+(-h) • z.1))
      (volume.prod volume) := by
  have ht : Continuous (fun z : Plane × Plane => K z.1 • r (z.2+(-h) • z.1)) :=
    (K.continuous.comp continuous_fst).smul (hc.comp (by fun_prop))
  refine (integrable_prod_iff ht.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards with z
    exact (hi.comp_add_right ((-h) • z)).smul (K z)
  · simp only [norm_smul,integral_const_mul,integral_add_right_eq_self (fun a => ‖r a‖)]
    exact K.integrable.norm.mul_const _

theorem average_integrable (K : 𝓢(Plane,ℂ)) (h : ℝ) (hc : Continuous r) (hi : Integrable r) :
    Integrable (average K h r) := (average_joint K h hc hi).integral_prod_right

theorem average_point (K : 𝓢(Plane,ℂ)) (h : ℝ) (hc : Continuous r) (hb : ∀ x, ‖r x‖ ≤ D)
    (x : Plane) : Integrable (fun z => K z • r (x+(-h) • z)) := by
  have hf : Continuous (fun z => K z • r (x+(-h) • z)) := K.continuous.smul (hc.comp (by fun_prop))
  refine (K.integrable.norm.mul_const D).mono' hf.aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem average_bound (K : 𝓢(Plane,ℂ)) (h : ℝ) (hb : ∀ x, ‖r x‖ ≤ D)
    (x : Plane) : ‖average K h r x‖ ≤ size K * D := by
  unfold average size
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (K.integrable.norm.mul_const D) ?_
  filter_upwards with z
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem average_continuous (K : 𝓢(Plane,ℂ)) (h : ℝ) (hc : Continuous r)
    (hb : ∀ x, ‖r x‖ ≤ D) : Continuous (average K h r) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro x
  unfold ContinuousAt average
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall (fun y => (average_point K h hc hb y).aestronglyMeasurable))
    ?_ (K.integrable.norm.mul_const D) ?_
  · filter_upwards with y
    filter_upwards with z
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · filter_upwards with z
    exact tendsto_const_nhds.smul (hc.continuousAt.comp (continuousAt_id.add continuousAt_const))

theorem average_increment (K : 𝓢(Plane,ℂ)) (h : ℝ) (hc : Continuous r)
    (hb : ∀ x, ‖r x‖ ≤ D) (j : Fin 2) (t : ℝ) :
    increment h j t (average K h r) = average K h (increment h j t r) := by
  funext x
  rw [increment,average,average,← integral_sub (average_point K h hc hb _) (average_point K h hc hb _),
    ← integral_smul,average]
  apply integral_congr_ae
  filter_upwards with z
  rw [increment,smul_comm,smul_sub,add_right_comm]
  simp only [smul_sub]

theorem average_fourier (K : 𝓢(Plane,ℂ)) (h : ℝ) (hc : Continuous f) (hi : Integrable f)
    (ξ : Plane) : 𝓕 (average K h f) ξ = 𝓕 K (h • ξ) * 𝓕 f ξ := by
  let G := fun x z => conj (posPhase x ξ)*(K z * f (x+(-h) • z))
  have hm : Continuous (Function.uncurry G) := by
    unfold G Function.uncurry posPhase
    fun_prop
  have ht : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (average_joint K h hc hi).swap.norm.mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    simp [Function.uncurry,G,norm_mul,Complex.norm_conj,phase_unit]
  have hp (z : Plane) : posPhase ((-h) • z) ξ = conj (posPhase z (h • ξ)) := by
    simp only [posPhase,real_inner_smul_left,real_inner_smul_right,← Complex.exp_conj,
      map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    congr 1
    ring
  have hs (z : Plane) : (∫ x, G x z) =
      conj (posPhase z (h • ξ)) * K z * direct f ξ := by
    calc
      _ = K z * direct (fun x => f (x+(-h) • z)) ξ := by
        rw [direct,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        unfold G
        ring
      _ = _ := by rw [direct_translate,hp]; ring
  rw [← direct_cyclic,SchwartzMap.fourier_coe,← direct_cyclic,← direct_cyclic]
  calc
    _ = ∫ x, ∫ z, G x z := by
      unfold direct average G
      simp_rw [smul_eq_mul,integral_const_mul]
    _ = ∫ z, ∫ x, G x z := integral_integral_swap ht
    _ = _ := by simp_rw [hs,integral_mul_const]; rfl

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
