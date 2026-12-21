import CoExteriorJets

/-! Paper 4.3. Build the integration field from the actual phase and show
smoothness of its divergence jointly in the parameters. The field only
needs to exist in a neighborhood of the active source. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate ContDiff
namespace Helmholtz.Paper.Window
open Helmholtz.Concentration Helmholtz.Paper.WKB

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set (P × Plane)} {Y : P → Velocity} {f : P → Amplitude}

open InnerProductSpace
variable {ψ : P → ScalarField}

def descent (φ : ScalarField) (y : Plane) :=
  (‖gradient φ y‖^2)⁻¹ • gradient φ y

theorem gradient_ne {φ : ScalarField} {y : Plane} (hn : fderiv ℝ φ y ≠ 0) :
    gradient φ y ≠ 0 := by
  intro h
  apply hn
  rw [← toDual_gradient,h,map_zero]

theorem descent_identity {φ : ScalarField} {y : Plane} (hn : fderiv ℝ φ y ≠ 0) :
    transport (descent φ) φ y = 1 := by
  rw [transport,descent,← inner_gradient_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,inv_mul_cancel₀]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (gradient_ne hn))

theorem descent_smooth (hp : smoothOnGraph K ψ)
    (hn : ∀ z ∈ K, fderiv ℝ (ψ z.1) z.2 ≠ 0) :
    smoothOnGraph K (fun p ↦ descent (ψ p)) := by
  intro z hz
  have hg : ContDiffAt ℝ ∞ (fun w : P × Plane ↦ gradient (ψ w.1) w.2) z :=
    (toDual ℝ Plane).symm.contDiff.contDiffAt.comp z (hp.derivative z hz)
  have he : ‖gradient (ψ z.1) z.2‖^2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (gradient_ne (hn _ hz)))
  exact ((hg.norm_sq ℝ).inv he).smul hg

theorem div_smooth (hy : smoothOnGraph K Y) :
    smoothOnGraph K (fun p ↦ drift (Y p) (fun _ ↦ 1)) := by
  intro z hz
  have h : ContDiffAt ℝ ∞ (fun w : P × Plane ↦ divergence (Y w.1) w.2) z := by
    unfold divergence
    apply ContDiffAt.sum
    intro i _
    exact ((hy.derivative z hz).clm_apply contDiffAt_const).inner ℝ contDiffAt_const
  have he (p : P) : normalizedField (Y p) (fun _ ↦ 1) = Y p := by
    ext x
    simp [normalizedField]
  simp only [drift,he]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z h

theorem unit_weight (Y : Velocity) (S : Set Plane) (n : ℕ) :
    jetBound Y S n 1 (asComplex (fun _ ↦ 1)) := by
  have h (c : ℂ) (hc : ‖c‖ ≤ 1) : jetBound Y S n 1 (fun _ ↦ c) := by
    induction n generalizing c with
    | zero => exact fun _ _ ↦ hc
    | succ n ih =>
      refine ⟨fun _ _ ↦ ⟨hc,contDiffAt_const⟩,?_⟩
      have hz : alongY Y (fun _ ↦ c) = (fun _ ↦ 0) := by
        funext x
        simp [alongY]
      rw [hz]
      exact ih 0 (by simp)
  have hu : asComplex (fun _ ↦ 1) = (fun _ ↦ 1) := by
    funext x
    simp [asComplex]
  rw [hu]
  exact h 1 (by simp)

#print axioms gradient_ne
#print axioms descent_identity
#print axioms descent_smooth
#print axioms div_smooth
#print axioms unit_weight
end Helmholtz.Paper.Window
end
