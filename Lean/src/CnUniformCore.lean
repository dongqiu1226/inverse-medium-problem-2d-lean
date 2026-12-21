import CnWeightedCore
import CnTestResolvent

/-!
Lemma 3.1, lines 582–590. Choose the transition before invoking Lemma
2.2. Use k=|ω| for both signs and transform the residual back into the
weighted Hilbert norm. No assumption about the resolvent at k=0.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.Concentration (basisVec)
open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent
open Helmholtz.WaveWindow.FirstWave
open Helmholtz.WaveWindow.FirstWave.PlanarTests
  (Sample Test Regular axis dir d₀ d₁ negLap valField opField value operator value_ae op_ae
    gradient green spatialLength length_nonneg poincare source source_mem value_square_upper
    space_mass source_square_upper disk_integrable line_deriv integral_direction_zero)
namespace Helmholtz.WaveWindow.Control


variable {B C k : ℝ} {m : Medium} {R : Resolvent} {u p : Space}

theorem weighted_control (hB : 0 < B) (hC : 0 ≤ C) (hm : OriginalMedium m)
    (hb : ∀ x, m x ≤ B) (hk : 0 < k) (hr : cutResolvent R m k 7 7)
    (hc : ‖R‖ ≤ C/k) (h : SmoothGraph m u p) :
    k*‖u‖ ≤ B*C*‖p-(k:ℂ)^2 • u‖ := by
  obtain ⟨φ,hφ,rfl,rfl⟩ := h.sample hm
  let f := sampleOf hφ
  let v := value hm.1.continuous f
  let q := operator hm.1.continuous hm.2.1 f
  change k*‖v‖ ≤ B*C*‖q-(k:ℂ)^2 • v‖
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ B * (k^2 * ∫ x, ‖φ x‖^2) := by
      rw [mul_pow,mul_left_comm B]
      exact mul_le_mul_of_nonneg_left
        (value_square_upper hm.1.continuous hm.2.1 hb f) (sq_nonneg _)
    _ ≤ B * (C^2 * ∫ x, ‖source m k f x‖^2) :=
      mul_le_mul_of_nonneg_left (sample_square hφ hm hk hr hc) hB.le
    _ ≤ B * (C^2 * (B*‖q-(k:ℂ)^2 • v‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (source_square_upper hm.1.continuous hm.2.1 hb k f) (sq_nonneg _)) hB.le
    _ = _ := by ring

theorem real_residual («ω» : ℝ) (u p : Space) :
    p-((|«ω»|:ℝ):ℂ)^2 • u = residual «ω» u p := by
  have he : ((«ω»^2:ℝ):ℂ) • u = («ω»^2:ℝ) • u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul ((«ω»^2:ℝ):ℂ) u,Lp.coeFn_smul («ω»^2:ℝ) u] with x hx hy
    rw [hx,hy,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [← Complex.ofReal_pow,sq_abs,he,residual]

theorem uniform_core {A : Set Medium} {R : Medium → ℝ → Resolvent}
    {B : ℝ} (hB : 0 < B) (hA : ∀ n ∈ A, OriginalMedium n)
    (hb : ∀ n ∈ A, ∀ x, n x ≤ B)
    (hR : ∀ n ∈ A, ∀ k : ℝ, 0 < k → cutResolvent (R n k) n k 7 7)
    (hcut : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ResolventBound A R a C) :
    ∃ κ L : ℝ, 0 < κ ∧ 0 < L ∧ ∀ n ∈ A, SymmetricCore (SmoothGraph n) κ ∧
      HighControl (SmoothGraph n) (transition κ) L := by
  have hk := spatialGap_pos B
  obtain ⟨C,hC,hc⟩ := hcut _ (transition_pos hk)
  refine ⟨spatialGap B,B*C+1,hk,by positivity,?_⟩
  intro n hn
  refine ⟨symmetric_core (hA _ hn) (hb _ hn),?_⟩
  intro «ω» hw u p hp
  have hw' := (transition_pos hk).trans_le hw
  have hh := weighted_control hB hC (hA _ hn) (hb _ hn) hw'
    (hR _ hn _ hw') (hc _ hn _ hw) hp
  rw [real_residual] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

#print axioms weighted_control
#print axioms real_residual
#print axioms uniform_core

end Helmholtz.WaveWindow.Control
end
