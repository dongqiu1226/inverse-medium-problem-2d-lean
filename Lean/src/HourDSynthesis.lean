import HourDBand
import CoPhysicalAngle

/-!
Construct the free synthesis on the same cut as the resolvent. One
angular normalization is used everywhere. The functional evaluating
the free Green response is continuous at each spatial point even
though an arbitrary element of L² has no point evaluation.
-/
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped Real Topology ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)
open Helmholtz.Paper.SmoothRows (anglesOf evalRow RowFamily Total angular_pairing planeWaves)
namespace Helmholtz.HourD

theorem incident_vectors (k : ℝ) :
    ∃ r : RowFamily, ∀ x, anglesOf (incoming k) r x ∧ ‖r x‖ = Real.sqrt (2*π) := by
  let f (x : Plane) (θ : ℝ) := conj (incoming k x θ)
  have hc (x : Plane) : Continuous (f x) := Complex.continuous_conj.comp
    ((incident_joint k).comp (continuous_const.prodMk continuous_id))
  have hm (x : Plane) : MemLp (f x) 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm (hc x).aestronglyMeasurable]
    exact compact_arc ((hc x).norm.pow _)
  let r := fun x => (hm x).toLp (f x)
  have hr (x : Plane) : anglesOf (incoming k) r x := (hm x).coeFn_toLp
  refine ⟨r,fun x => ⟨hr x,?_⟩⟩
  have he : ‖r x‖^2 = 2*π := by
    rw [← angle_energy,← arc_mass]
    apply integral_congr_ae
    filter_upwards [hr x] with θ hθ
    rw [hθ,Complex.norm_conj,incoming,inc_unit,one_pow]
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

theorem plane_evaluation (k : ℝ) :
    ∃ E : Plane → CircleL2 →L[ℂ] ℂ, ∀ x g,
      E x g = planeWaves k g x ∧ ‖E x g‖ ≤ (Real.sqrt (2*π)/(2*π))*‖g‖ := by
  obtain ⟨r,hr⟩ := incident_vectors k
  let E (x : Plane) := (((2*π:ℝ):ℂ)⁻¹) • innerSL ℂ (r x)
  refine ⟨E,?_⟩
  intro x g
  have he : E x g = evalRow (r x) g := by
    change (((2*π:ℝ):ℂ)⁻¹) * inner ℂ (r x) g = _
    rw [evalRow,div_eq_mul_inv,mul_comm]
  rw [he,← incoming_eq,angular_pairing (hr x).1]
  refine ⟨rfl,?_⟩
  rw [evalRow,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((norm_inner_le_norm _ _).trans_eq
    (by rw [(hr x).2])) (by positivity)

theorem free_synthesis {k : ℝ} (hk : 0 < k) (S : ℝ) :
    ∃ W : Synthesis, FreeSynthesis W k S := by
  obtain ⟨E,hE⟩ := plane_evaluation k
  let U := fun g : CircleL2 => onBall S (planeWaves k g) (herglotz k hk g).1
  have hu (g : CircleL2) : ∀ᵐ x : Plane, U g x = (ball S).indicator (planeWaves k g) x :=
    ball_ae S _ _
  let T : CircleL2 →ₗ[ℂ] Space :=
    { toFun := U
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hu (f+g),hu f,hu g,Lp.coeFn_add (U f) (U g)] with x h₁ h₂ h₃ h₄
        rw [h₄,Pi.add_apply,h₁,h₂,h₃]
        by_cases hx : x ∈ ball S
        · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx,
            ← (hE x _).1,← (hE x f).1,← (hE x g).1,map_add]
        simp [hx]
      map_smul' := by
        intro c f
        change U (c • f) = c • U f
        apply Lp.ext
        filter_upwards [hu (c • f),hu f,Lp.coeFn_smul c (U f)] with x h₁ h₂ h₃
        rw [h₃,Pi.smul_apply,h₁,h₂]
        by_cases hx : x ∈ ball S
        · rw [indicator_of_mem hx,indicator_of_mem hx,← (hE x _).1,← (hE x f).1,map_smul]
        simp [hx] }
  have hb (g : CircleL2) : ‖T g‖ ≤ Real.sqrt (2*π)/(2*π)*volumeFactor S*‖g‖ := by
    rw [mul_right_comm]
    apply ball_norm (herglotz _ hk g).1 (by positivity)
    intro x _
    rw [← (hE x g).1]
    exact (hE x g).2
  exact ⟨T.mkContinuous _ hb,hu⟩

theorem green_evaluation {H : Profile} {k S : ℝ} (h : Nicholson H) (d : Relations H)
    (hS : 0 < S) (hk : 0 < k) :
    ∃ E : Plane → Space →L[ℂ] ℂ, ∀ x f, E x f = freeField H k (ballSource S f) x := by
  obtain ⟨C,_,hrow⟩ := row_estimate h d hS hk
  let T (x : Plane) : Space →ₗ[ℂ] ℂ :=
    { toFun := fun f => freeImage H S k f x
      map_add' := by
        intro f g
        rw [freeImage,freeImage,freeImage,← integral_add (hrow x f).1 (hrow x g).1]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (s := ball S) (Lp.coeFn_add f g)] with y hy
        rw [hy,Pi.add_apply,mul_add]
      map_smul' := by
        intro c f
        change freeImage H S k (c • f) x = c * freeImage H S k f x
        rw [freeImage,freeImage,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (s := ball S) (Lp.coeFn_smul c f)] with y hy
        rw [hy,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  let z := (k:ℂ)^2
  have hz : z ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hk.ne')
  refine ⟨fun x => z⁻¹ • (T x).mkContinuous C (fun f => (hrow x f).2),?_⟩
  intro x f
  change z⁻¹ * freeImage H S k f x = _
  rw [free_image_eq]
  exact inv_mul_cancel_left₀ hz _

theorem represent_rows (E : Plane → CircleL2 →L[ℂ] ℂ) :
    ∃ (U : Total) (r : RowFamily), (∀ x, anglesOf U r x) ∧
      ∀ g x, synthesisValue U g x = E x g := by
  let z := ((2*π:ℝ):ℂ)
  let r (x : Plane) := (toDual ℂ CircleL2).symm (z • E x)
  let U (x : Plane) (θ : ℝ) := conj (r x θ)
  have hr (x : Plane) : anglesOf U r x := Eventually.of_forall fun θ => by simp [U]
  refine ⟨U,r,hr,?_⟩
  intro g x
  have he : inner ℂ (r x) g = z*E x g :=
    toDual_symm_apply (𝕜 := ℂ) (y := z • E x)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [angular_pairing (hr x),evalRow,he]
  exact mul_div_cancel_left₀ _ hz

#print axioms free_synthesis
#print axioms green_evaluation
#print axioms represent_rows
end Helmholtz.HourD
end
