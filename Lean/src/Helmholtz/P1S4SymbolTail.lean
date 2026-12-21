import Helmholtz.P1S4Leg
import Helmholtz.P1Fourier

/-! Lemma 4.7, C. Uniform Fourier tails in the output spatial
variable of a physical symbol. Momentum is a parameter. The
bound has arbitrarily many powers of h and an integrable weight. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Embed Helmholtz.P1Short
open Helmholtz.P1Fourier
open scoped Real SchwartzMap ContDiff
namespace Helmholtz.P1S4Actual

variable {b : Symbol}

def base (b : Symbol) (ξ x : Plane) := lift b (x,ξ)

theorem Pure.base_support (hb : Pure b) (ξ : Plane) :
    tsupport (base b ξ) ⊆ Prod.fst '' tsupport (Function.uncurry b) := by
  apply closure_minimal _ (hb.compact.isCompact.image continuous_fst).isClosed
  intro x hx
  refine ⟨(x,ξ),subset_tsupport _ ?_,rfl⟩
  intro h
  exact hx (by simp [base,lift,show b x ξ = 0 from h])

theorem Pure.base_compact (hb : Pure b) (ξ : Plane) : HasCompactSupport (base b ξ) :=
  (hb.compact.isCompact.image continuous_fst).of_isClosed_subset isClosed_closure
    (hb.base_support ξ)

theorem Pure.base_smooth (hb : Pure b) (ξ : Plane) : ContDiff ℝ ∞ (base b ξ) :=
  Complex.ofRealCLM.contDiff.comp (hb.smooth.comp (contDiff_id.prodMk contDiff_const))

def Pure.sectionAt (hb : Pure b) (ξ : Plane) : 𝓢(Plane,ℂ) :=
  (hb.base_compact ξ).toSchwartzMap (hb.base_smooth ξ)

theorem Pure.uniform_slices (hb : Pure b) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Plane, ∀ j ≤ N,
      (∫ x, ‖iteratedFDeriv ℝ j (hb.sectionAt ξ) x‖) ≤ C := by
  obtain ⟨C,hC,h₁⟩ := finite_budget hb.cutoff N
  obtain ⟨h,hh⟩ := h₁.exists
  obtain ⟨_,_,ha⟩ := budget hb.smooth hb.compact
  let K := Prod.fst '' tsupport (Function.uncurry b)
  have hk : IsCompact K := hb.compact.isCompact.image continuous_fst
  refine ⟨volume.real K * ((N.factorial:ℝ)*C),by positivity,?_⟩
  intro ξ j hj
  apply compact_budget hk _ (hb.base_support ξ)
  intro y _
  refine (symbol_slice j ha.smooth (fun i hi => hh i (hi.trans hj)) y ξ).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hC.le

theorem Pure.exterior (hb : Pure b) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h > 0, ∀ ξ x : Plane, δ/h ≤ ‖x‖ →
      ‖𝓕 (base b ξ) x‖ ≤ C*h^N*weightZ x := by
  obtain ⟨D,hD,h₁⟩ := hb.uniform_slices (N+3)
  let A := 2^(N+3) * factor (N+3) * D
  have ha : 0 ≤ A := by unfold A factor; positivity
  refine ⟨(1+A)*(δ⁻¹)^N,by positivity,?_⟩
  intro h hh ξ x hx
  have hp := spatial_to_fourier (hb.sectionAt ξ) (N+3) D hD (h₁ ξ) x
  refine hp.trans ?_
  rw [Nat.cast_add,Nat.cast_ofNat,neg_add,Real.rpow_add (by positivity),
    Real.rpow_neg (by positivity),Real.rpow_natCast]
  have hi : (1+‖x‖)⁻¹ ≤ δ⁻¹*h := by
    rw [show δ⁻¹*h = (δ/h)⁻¹ by field_simp]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (hx.trans
      (le_add_of_nonneg_left zero_le_one))
  have he := pow_le_pow_left₀ (show 0 ≤ (1+‖x‖)⁻¹ by positivity) hi N
  rw [inv_pow,mul_pow] at he
  unfold weightZ
  change A * (_ * _) ≤ _
  rw [← mul_assoc A]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    he (by positivity) (by positivity : 0 ≤ 1+A)) (by positivity)).trans_eq (by ring)

#print axioms Pure.base_support
#print axioms Pure.base_compact
#print axioms Pure.base_smooth
#print axioms Pure.uniform_slices
#print axioms Pure.exterior
end Helmholtz.P1S4Actual
end
