import HourAMeasured
import WFA3Actual
import ScProjectedLow

/-!
Causal three-leg correction, Lemma 4.7. The two spectral integrals
use the full time interval and the middle leg uses the positive half.
Fubini is applied first to the two spatial variables on the supports
of the multipliers. No estimate of the product of two L² kernels is
needed here.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open MeasureTheory Set Filter
open Helmholtz.P1S4Actual (Test test_integral)
open Helmholtz.P1S4Integral (Field Kernel term)
open scoped Real ComplexConjugate

variable {T : ℝ} {I : Set ℝ} {q v L N : Field} {K : Kernel}

def times (T : ℝ) := Icc (-T) T
def future (T : ℝ) := Ioi (0:ℝ) ∩ times T

theorem exchange (hi : I ⊆ times T)
    (hq : Test q) {G : Plane → ℝ → ℂ} (hg : Continuous (Function.uncurry G))
    (hz : ∀ x t, q x = 0 → G x t = 0) :
    (∫ x, ∫ t in I, G x t) = ∫ t in I, ∫ x, G x t := by
  let S := tsupport q
  have h₁ : (∫ x, ∫ t in I, G x t) = ∫ x in S, ∫ t in I, G x t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro x hx
    simp only [hz x _ (image_eq_zero_of_notMem_tsupport hx),integral_zero]
  have h₂ (t : ℝ) : (∫ x, G x t) = ∫ x in S, G x t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hz x t (image_eq_zero_of_notMem_tsupport hx))).symm
  have h : Integrable (Function.uncurry G)
      (((volume : Measure Plane).restrict S).prod ((volume : Measure ℝ).restrict I)) := by
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (hq.compact.isCompact.prod
      (show IsCompact (times T) from isCompact_Icc))).mono_set
        (fun _ hx => ⟨hx.1,hi hx.2⟩)
  simp_rw [h₁,h₂]
  exact integral_integral_swap h

/-- The outer spectral leg. -/
theorem average_right {U : ℝ → Field}
    (hL : Continuous L) (hU : Continuous (Function.uncurry U))
    (hK : Continuous (Function.uncurry K)) (hq : Test q) (hv : Test v) (T : ℝ) :
    term L (fun y => ∫ t in times T, U t y) K q v =
      ∫ t in times T, term L (U t) K q v := by
  let F := fun y z => L z * (q z*K z y)
  have hf : Continuous (Function.uncurry F) :=
    (hL.comp continuous_snd).mul ((hq.cont.comp continuous_snd).mul
      (hK.comp (continuous_snd.prodMk continuous_fst)))
  have hc := test_integral hf hq (by intro y z hz; simp [F,hz])
  let G := fun y t => U t y * (v y * ∫ z, F y z)
  have hg : Continuous (Function.uncurry G) :=
    (hU.comp (continuous_snd.prodMk continuous_fst)).mul
      ((hv.cont.comp continuous_fst).mul (hc.comp continuous_fst))
  have he := exchange (Subset.refl (times T)) hv hg (by intro y t hy; simp [G,hy])
  simp only [G,integral_mul_const] at he
  exact he

/-- Exchange the first spatial integral against one moving kernel.
The fixed factor is integrated only after this exchange. -/
theorem average_inner (hi : I ⊆ times T) (hq : Test q) (hv : Test v)
    (hN : Continuous N) (F : ℝ → Plane → Plane → ℂ)
    (hf : Continuous (fun p : (ℝ × Plane) × Plane => F p.1.1 p.1.2 p.2))
    (hz : ∀ t y z, q z = 0 → F t y z = 0) :
    (∫ y, N y * (v y * ∫ z, ∫ t in I, F t y z)) =
      ∫ t in I, ∫ y, N y * (v y * ∫ z, F t y z) := by
  have he (y : Plane) : (∫ z, ∫ t in I, F t y z) = ∫ t in I, ∫ z, F t y z := by
    exact exchange hi hq (G := fun z t => F t y z)
      (hf.comp (by fun_prop : Continuous (fun p : Plane × ℝ => ((p.2,y),p.1))))
      (fun z t => hz t y z)
  have hc := test_integral (G := fun p : ℝ × Plane => F p.1 p.2) hf hq
    (fun _ _ => hz _ _ _)
  let G := fun y t => N y * (v y * ∫ z, F t y z)
  have hg : Continuous (Function.uncurry G) :=
    (hN.comp continuous_fst).mul ((hv.cont.comp continuous_fst).mul
      (hc.comp (continuous_snd.prodMk continuous_fst)))
  have h := exchange hi hv hg (by intro y t hy; simp [G,hy])
  simp only [G,integral_const_mul] at h
  simp_rw [he]
  exact h

theorem average_left {U : ℝ → Field}
    (hU : Continuous (Function.uncurry U)) (hN : Continuous N)
    (hK : Continuous (Function.uncurry K)) (hq : Test q) (hv : Test v) (T : ℝ) :
    term (fun z => ∫ t in times T, U t z) N K q v =
      ∫ t in times T, term (U t) N K q v := by
  let F := fun t y z => U t z * (q z*K z y)
  have hf : Continuous (fun p : (ℝ × Plane) × Plane => F p.1.1 p.1.2 p.2) :=
    (hU.comp (by fun_prop : Continuous (fun p : (ℝ × Plane) × Plane => (p.1.1,p.2)))).mul
      ((hq.cont.comp continuous_snd).mul
        (hK.comp (by fun_prop : Continuous (fun p : (ℝ × Plane) × Plane => (p.2,p.1.2)))))
  have he := average_inner (Subset.refl (times T)) hq hv hN F hf
    (by intro t y z hz; simp [F,hz])
  simp only [F,integral_mul_const] at he
  exact he

theorem average_center {U : ℝ → Kernel}
    (hL : Continuous L) (hN : Continuous N)
    (hU : Continuous (fun p : ℝ × Plane × Plane => U p.1 p.2.1 p.2.2))
    (hq : Test q) (hv : Test v) (T : ℝ) :
    term L N (fun z y => ∫ t in future T, U t z y) q v =
      ∫ t in future T, term L N (U t) q v := by
  let F := fun t y z => L z * (q z*U t z y)
  have hf : Continuous (fun p : (ℝ × Plane) × Plane => F p.1.1 p.1.2 p.2) :=
    (hL.comp continuous_snd).mul ((hq.cont.comp continuous_snd).mul
      (hU.comp (by fun_prop : Continuous (fun p : (ℝ × Plane) × Plane => (p.1.1,p.2,p.1.2)))))
  have he := average_inner (show future T ⊆ times T from inter_subset_right) hq hv hN F hf
    (by intro t y z hz; simp [F,hz])
  simp only [F,integral_const_mul] at he
  exact he

theorem average_bound {f : ℝ → ℂ} {A : ℝ}
    (ha : 0 ≤ A) (hm : MeasurableSet I) (hi : I ⊆ times T)
    (hb : ∀ t ∈ I, ‖f t‖ ≤ A) :
    ‖∫ t in I, f t‖ ≤ volume.real (times T)*A := by
  have ht : volume (times T) < ⊤ := (show IsCompact (times T) from isCompact_Icc).measure_lt_top
  have hf := (measure_mono hi).trans_lt ht
  have h := norm_integral_le_of_norm_le (show IntegrableOn (fun _ : ℝ => A) I from integrableOn_const hf.ne)
    ((ae_restrict_mem hm).mono hb)
  rw [setIntegral_const,smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono ht.ne (measure_mono hi)) ha)

theorem average_cont {U : ℝ → Field} (hU : Continuous (Function.uncurry U)) (T : ℝ) :
    Continuous (fun x => ∫ t in times T, U t x) :=
  continuous_parametric_integral_of_continuous (f := fun x t => U t x)
    (hU.comp (continuous_snd.prodMk continuous_fst)) isCompact_Icc

theorem average_three {L N : ℝ → Field} {K : ℝ → Kernel}
    (hL : Continuous (Function.uncurry L)) (hN : Continuous (Function.uncurry N))
    (hK : Continuous (fun p : ℝ × Plane × Plane => K p.1 p.2.1 p.2.2))
    (hq : Test q) (hv : Test v) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ u ∈ times T, ∀ t ∈ future T, ∀ w ∈ times T,
      ‖term (L u) (N w) (K t) q v‖ ≤ A) :
    ‖term (fun z => ∫ u in times T, L u z) (fun y => ∫ w in times T, N w y)
      (fun z y => ∫ t in future T, K t z y) q v‖ ≤
      volume.real (times T)^3*A := by
  let W := volume.real (times T)
  have hw : 0 ≤ W := ENNReal.toReal_nonneg
  rw [average_center (average_cont hL T) (average_cont hN T) hK hq hv]
  rw [show volume.real (times T)^3*A = W*(W*(W*A)) by unfold W; ring]
  refine average_bound (by positivity : 0 ≤ W*(W*A))
    (measurableSet_Ioi.inter measurableSet_Icc) inter_subset_right ?_
  intro t ht
  have ht' : Continuous (Function.uncurry (K t)) :=
    hK.comp (continuous_const.prodMk continuous_id)
  rw [average_left hL (average_cont hN T) ht' hq hv]
  refine average_bound (by positivity : 0 ≤ W*A) measurableSet_Icc (Subset.refl (times T)) ?_
  intro u hu
  have hLu : Continuous (L u) := hL.comp ((continuous_const (y := u)).prodMk continuous_id)
  rw [average_right hLu hN ht' hq hv T]
  exact average_bound ha measurableSet_Icc (Subset.refl (times T))
    (fun w hw => hb u hu t ht w hw)

theorem scalar_term (a b c : ℂ) (L N : Field) (K : Kernel) (q v : Field) :
    term (fun z => a*L z) (fun y => b*N y) (fun z y => c*K z y) q v =
      (a*b*c)*term L N K q v := by
  have he (y : Plane) : (∫ z, a*L z*(q z*(c*K z y))) =
      (a*c)*(∫ z, L z*(q z*K z y)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring
  simp only [term,he]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

end Helmholtz.Nontrapping.ShellGain.Causal
end
