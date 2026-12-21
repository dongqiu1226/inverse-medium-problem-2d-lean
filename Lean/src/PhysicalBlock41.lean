import Helmholtz.LongChain
import Helmholtz.ForwardModel

/-! Proposition 4.1, main.tex 755–767. The estimate for a fixed family and its
consequence on a closed Fourier annulus. Statement is the target for a family.
The implication below does not supply the propagation estimate. -/
noncomputable section
namespace Helmholtz.Main.Block41
open Set Filter MeasureTheory Helmholtz.Data Helmholtz.Acoustic
open Helmholtz.Nontrapping Helmholtz.Nontrapping.LongChain
open scoped ContDiff

def Cut (ℓ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun z : Nontrapping.Plane => ℓ ‖z‖) ∧
  tsupport (fun z : Nontrapping.Plane => ℓ ‖z‖) ⊆ {z | 1/2 < ‖z‖ ∧ ‖z‖ < 4} ∧
  ∀ r ∈ Icc (1:ℝ) 2, ℓ r = 1

def Bound (S : Set Medium) (F : Forward) (ℓ : ℝ → ℂ) : Prop :=
  ∃ (T : ℝ → Op) (a b C d L : ℝ), SymbolOf T (fun z => ℓ ‖z‖) ∧
    0 < a ∧ a < b ∧ 0 < C ∧ 0 < d ∧ 0 < L ∧
    ∀ u ∈ S, ∀ v ∈ S, ∀ h : ℝ, 0 < h → h < d →
      IntegrableOn (fun k => mismatch F u v k ^ 2) (Icc (a/h) (b/h)) ∧
      ‖T h (contrast u v)‖ ≤ C * Real.sqrt h * window (mismatch F u v) a b h +
        C * Real.sqrt h * (quarterClosed (mediumProfile u v) (L/h) +
          negativeNorm (mediumProfile u v))

def Statement (S : Set Medium) : Prop :=
  ∀ F : Forward, ForwardProblem S F → ∀ ℓ : ℝ → ℂ, Cut ℓ → Bound S F ℓ

def mass (u v : Medium) (h : ℝ) :=
  Real.sqrt (∫ z in {z : ℂ | h * ‖z‖ ∈ Icc (1:ℝ) 2}, ‖mediumProfile u v z‖ ^ 2)

variable {S : Set Medium} {F : Forward} {ℓ : ℝ → ℂ} {T : ℝ → Op}

/-- Restrict Plancherel's identity to the plateau, preserving both endpoints. -/
theorem plateau (one : ∀ r ∈ Icc (1:ℝ) 2, ℓ r = 1)
    (sym : SymbolOf T (fun z => ℓ ‖z‖)) (u v : Medium) {h : ℝ} (hh : 0 < h) :
    mass u v h ≤ ‖T h (contrast u v)‖ := by
  obtain ⟨hi,he⟩ := angular_energy (radial_representation T ℓ sym u v hh)
  unfold mass
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,?_⟩
  rw [he]
  have hm : MeasurableSet {z : ℂ | h * ‖z‖ ∈ Icc (1:ℝ) 2} :=
    (measurable_const.mul measurable_norm) measurableSet_Icc
  refine le_trans ?_ (setIntegral_le_integral (s := {z : ℂ | h * ‖z‖ ∈ Icc (1:ℝ) 2})
    hi (Eventually.of_forall fun _ => sq_nonneg _))
  apply le_of_eq
  apply setIntegral_congr_fun hm
  intro z hz
  simp only [density,one _ hz,one_mul]

theorem on_ring (cut : Cut ℓ) (estimate : Bound S F ℓ) :
    ∃ a b C d L : ℝ, 0 < a ∧ a < b ∧ 0 < C ∧ 0 < d ∧ 0 < L ∧
    ∀ u ∈ S, ∀ v ∈ S, ∀ h : ℝ, 0 < h → h < d →
      IntegrableOn (fun k => mismatch F u v k ^ 2) (Icc (a/h) (b/h)) ∧
      mass u v h ≤ C * Real.sqrt h * window (mismatch F u v) a b h +
        C * Real.sqrt h * (quarterClosed (mediumProfile u v) (L/h) +
          negativeNorm (mediumProfile u v)) := by
  obtain ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,est⟩ := estimate
  refine ⟨a,b,C,d,L,ha,hb,hC,hd,hL,?_⟩
  intro u hu v hv h hh hs
  obtain ⟨hi,he⟩ := est u hu v hv h hh hs
  exact ⟨hi,(plateau cut.2.2 sym u v hh).trans he⟩

#print axioms plateau
#print axioms on_ring
end Helmholtz.Main.Block41
end
