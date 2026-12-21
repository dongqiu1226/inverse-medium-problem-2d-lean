import Helmholtz.P1S6Diagonal
import Mathlib.Analysis.Normed.Module.Basic

/-! Section 6, lines 2513–2555, C. Transfer of a bounded-sequence
semiclassical estimate to a parameter family with polynomial symbol bounds.
A homogeneous degree-two estimate covers the Weyl composition error. -/
noncomputable section
open Filter
open scoped Topology
namespace Helmholtz.Instability.P1Uniform

variable {ι J S : Type*} [SMul ℝ S]

theorem small_parameter {N h : ι → ℝ} (hp : ∀ x, 0 < h x)
    (hl : ∀ x, 1 ≤ N x → h x ≤ (N x)⁻¹)
    (x : ℕ → ι) (hx : ∀ i : ℕ, (i:ℝ)+1 ≤ N (x i)) :
    Tendsto (fun i => h (x i)) atTop (𝓝 0) := by
  have hN : Tendsto (fun i => N (x i)) atTop atTop :=
    tendsto_atTop_mono (fun i => by linarith [hx i] : ∀ i : ℕ, (i:ℝ) ≤ N (x i))
      tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hN.inv_tendsto_atTop (fun i => (hp _).le)
    (fun i => hl _ (by linarith [hx i,Nat.cast_nonneg (α:=ℝ) i]))

theorem uniform_homogeneous (N h : ι → ℝ) (hp : ∀ x, 0 < h x)
    (hl : ∀ x, 1 ≤ N x → h x ≤ (N x)⁻¹)
    (p : J → S → ℝ) (hp' : ∀ j a (c : ℝ), 0 < c → p j (c • a) = c * p j a)
    (F : ℝ → S → ℝ) (d : ℕ)
    (hom : ∀ t a (c : ℝ), 0 < c → F t (c • a) = c^d * F t a)
    (classicalEstimate : ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop (𝓝 0) →
      ∀ u : ℕ → S, (∀ j, Bounded (fun i => p j (u i))) →
      ∃ C : ℝ, ∀ᶠ i in atTop, F (t i) (u i) ≤ C)
    (a : ι → S) (ha : ∀ j, Polynomial N (fun x => p j (a x))) :
    Polynomial N (fun x => F (h x) (a x)) := by
  apply diagonal N _ d
  intro x hx
  let c := fun i => (N (x i)^i)⁻¹
  have hc (i) : 0 < c i :=
    inv_pos.mpr (pow_pos (by linarith [hx i,Nat.cast_nonneg (α:=ℝ) i]) _)
  have hb (j) : Bounded (fun i => p j (c i • a (x i))) := by
    simp_rw [fun i => hp' j (a (x i)) (c i) (hc i)]
    exact (ha j).rescale x hx
  obtain ⟨C,hC⟩ := classicalEstimate _ (fun i => hp (x i)) (small_parameter hp hl x hx)
    (fun i => c i • a (x i)) hb
  refine ⟨C,hC.mono (fun i hi => ?_)⟩
  rw [hom _ _ _ (hc i)] at hi
  exact hi
#print axioms small_parameter
#print axioms uniform_homogeneous
end Helmholtz.Instability.P1Uniform
