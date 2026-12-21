import CoWKBTransportNorm

/-! Paper 1533. Control the formal adjoint of Y/(YΨ) by repeated
differentiation along Y. All derivatives are required only on the integration region. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

def jetBound (Y : Velocity) (S : Set Plane) : ℕ → ℝ → Amplitude → Prop
  | 0, A, f => ∀ x ∈ S, ‖f x‖ ≤ A
  | n+1, A, f => (∀ x ∈ S, ‖f x‖ ≤ A ∧ ContDiffAt ℝ 1 f x) ∧
      jetBound Y S n A (alongY Y f)

variable {Y : Velocity} {S : Set Plane} {n m : ℕ} {A B : ℝ} {f g : Amplitude}

theorem jetBound.value (hf : jetBound Y S n A f) : ∀ x ∈ S, ‖f x‖ ≤ A := by
  cases n with
  | zero => exact hf
  | succ n => exact fun x hx ↦ (hf.1 x hx).1

theorem jetBound.restrict (hf : jetBound Y S n A f) (hm : m ≤ n) :
    jetBound Y S m A f := by
  induction m generalizing n f with
  | zero => exact hf.value
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => exact ⟨hf.1,ih hf.2 (by omega)⟩

theorem jetBound.increase (hf : jetBound Y S n A f) (ha : A ≤ B) :
    jetBound Y S n B f := by
  induction n generalizing f with
  | zero => exact fun x hx ↦ (hf.value x hx).trans ha
  | succ n ih => exact ⟨fun x hx ↦ ⟨(hf.value x hx).trans ha,(hf.1 x hx).2⟩,ih hf.2⟩

theorem jetBound.on_open (hf : jetBound Y S n A f) (ho : IsOpen S) (he : EqOn f g S) :
    jetBound Y S n A g := by
  induction n generalizing f g with
  | zero =>
    intro x hx
    rw [← he hx]
    exact hf.value x hx
  | succ n ih =>
    refine ⟨fun x hx ↦ ⟨by rw [← he hx]; exact hf.value x hx,?_⟩,ih hf.2 ?_⟩
    · exact (hf.1 x hx).2.congr_of_eventuallyEq
        ((show ∀ᶠ y in 𝓝 x, y ∈ S from ho.mem_nhds hx).mono (fun y hy ↦ (he hy).symm))
    · intro x hx
      have h : f =ᶠ[𝓝 x] g := (show ∀ᶠ y in 𝓝 x, y ∈ S from ho.mem_nhds hx).mono (fun y hy ↦ he hy)
      unfold alongY
      rw [h.fderiv_eq]

theorem jetBound.plus (ho : IsOpen S) (hf : jetBound Y S n A f)
    (hg : jetBound Y S n B g) : jetBound Y S n (A+B) (f+g) := by
  induction n generalizing f g with
  | zero => exact fun x hx ↦ (norm_add_le _ _).trans (add_le_add (hf.value x hx) (hg.value x hx))
  | succ n ih =>
    refine ⟨fun x hx ↦ ⟨(norm_add_le _ _).trans (add_le_add (hf.value x hx) (hg.value x hx)),
      (hf.1 x hx).2.add (hg.1 x hx).2⟩,(ih hf.2 hg.2).on_open ho ?_⟩
    intro x hx
    unfold alongY
    rw [(((hf.1 x hx).2.differentiableAt one_ne_zero).hasFDerivAt.add ((hg.1 x hx).2.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    rfl

#print axioms jetBound.value
#print axioms jetBound.restrict
#print axioms jetBound.increase
#print axioms jetBound.on_open
#print axioms jetBound.plus
end Helmholtz.Paper.WKB
end
