import ScFixedTail

/-!
Lemmas 4.7 and 4.8. The Fourier transform of a local
product tested outside a momentum patch. Absolute
integrability is proved on the actual spectrum.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def spectralL1 (p : Plane → ℂ) := ∫ ξ, ‖p ξ‖
def insideBall (h R : ℝ) (p : Plane → ℂ) : Prop :=
  ∀ η, p η ≠ 0 → ‖scaled h η‖ ≤ R

def expanded (h δ : ℝ) (p : Plane → ℂ) (β : Plane → ℝ) : Prop :=
  ∀ ξ η, p η ≠ 0 → dist (scaled h ξ) (scaled h η) < δ → β (scaled h ξ) = 1

variable {p a : Plane → ℂ} {β : Plane → ℝ} {M h δ R A : ℝ}

theorem direct_cont (ha : Integrable a) : Continuous (direct a) := by
  rw [show direct a = incomingRow a from (funext (incoming_direct a)).symm]
  exact incoming_cont ha

theorem direct_bound_at (hp : Integrable p) (ha : Integrable a)
    (hA : 0 ≤ A) (ξ : Plane) (hb : ∀ η, p η ≠ 0 → ‖direct a (ξ+η)‖ ≤ A) :
    ‖direct (fun y ↦ a y * incomingRow p y) ξ‖ ≤ A*spectralL1 p := by
  have hc : Continuous (fun η ↦ direct a (ξ+η)) :=
    (direct_cont ha).comp (continuous_const.add continuous_id)
  have ht (η : Plane) : ‖p η*direct a (ξ+η)‖ ≤ A*‖p η‖ := by
    by_cases h : p η = 0
    · simp [h]
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb η h) (norm_nonneg _)
  have hi := hp.norm.const_mul A
  have hg := hi.mono' (hp.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall ht)
  rw [row_direct hp ha]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hg.norm hi ht).trans_eq ?_)
  rw [integral_const_mul,spectralL1]

theorem reflected_inside (hp : insideBall h R p) : insideBall h R (reflected p) := by
  intro η hη
  have h := hp (-η) (fun he ↦ hη (by simp [reflected,he]))
  simpa only [scaled,smul_neg,norm_neg] using h

theorem reflected_separation (hb : expanded h δ p β)
    {ξ η : Plane} (he : β (scaled h ξ) ≠ 1)
    (hp : reflected p η ≠ 0) :
    δ ≤ ‖scaled h (ξ+η)‖ := by
  have hp' : p (-η) ≠ 0 := fun h ↦ hp (by simp [reflected,h])
  by_contra! h
  apply he
  refine hb ξ (-η) hp' ?_
  simpa only [dist_eq_norm,scaled,smul_neg,sub_neg_eq_add,smul_add] using h

def conjugateAtom (a p : Plane → ℂ) (x : Plane) :=
  conj (a x * incomingRow p x)

theorem atom_factor (a p : Plane → ℂ) :
    conjugateAtom a p = fun x ↦ conj (a x) * incomingRow (reflected p) x := by
  funext x
  rw [conjugateAtom,map_mul,conjugate_incoming]

theorem reflected_mass (p : Plane → ℂ) : spectralL1 (reflected p) = spectralL1 p := by
  unfold spectralL1
  simp only [reflected,Complex.norm_conj]
  exact integral_neg_eq_self (fun x ↦ ‖p x‖) volume


theorem atom_leak (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (hd : 0 < δ) (hR : 0 ≤ R) (hM : 0 < M) :
    ∃ D : ℝ, 0 < D ∧ ∀ h, 0 < h → ∀ p : Plane → ℂ,
      Integrable p → insideBall h R p →
      ∀ β : Plane → ℝ, expanded h δ p β →
      ∀ ξ : Plane, β (scaled h ξ) ≠ 1 →
      ‖direct (conjugateAtom a p) ξ‖ ≤ D*h^M*spectralL1 p*radialTail ‖ξ‖ := by
  have hc : ContDiff ℝ ∞ (fun x ↦ conj (a x)) :=
    Complex.conjCLE.contDiff.comp ha
  have hs : HasCompactSupport (fun x ↦ conj (a x)) := by
    refine (show IsCompact (tsupport a) from hk).of_isClosed_subset
      isClosed_closure (closure_mono ?_)
    intro x hx he
    exact hx (by simp [he])
  obtain ⟨D,hD,h⟩ := fixed_tail hc hs hd hR hM
  refine ⟨D,hD,?_⟩
  intro s hs' p hp hu β hb ξ hx
  rw [atom_factor]
  have ht := direct_bound_at (reflected_integrable hp)
    (hc.continuous.integrable_of_hasCompactSupport hs)
    (show 0 ≤ D*s^M*radialTail ‖ξ‖ by unfold radialTail; positivity) ξ
    (fun η hy ↦ h s hs' ξ η (reflected_inside hu _ hy) (reflected_separation hb hx hy))
  exact ht.trans_eq (by rw [reflected_mass]; ring)

#print axioms direct_cont
#print axioms direct_bound_at
#print axioms reflected_inside
#print axioms reflected_separation
#print axioms atom_factor
#print axioms reflected_mass
#print axioms atom_leak

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
