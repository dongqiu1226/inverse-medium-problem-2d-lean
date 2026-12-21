import Helmholtz.P1S4Domain
import Helmholtz.P1S4Functional
import Helmholtz.P1S4ReadKernel

/-! Lemma 4.2, lines 895–898, C. The uncut propagator is
constructed by the continuous functional calculus for the actual
resolvent. The bound is uniform in time and in the smoothing family.
No assumption on graph norms or on the kernel is used. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed Helmholtz.P1S4Calculus
open scoped Real InnerProduct Classical
namespace Helmholtz.P1S4Resolvent

def IsResolvent (m : Plane → ℝ) (h : ℝ) (J : Op) :=
  ∀ f g : State, Graph m h g (f-g) ↔ J f = g

def resolvent (m : Plane → ℝ) (h : ℝ) : Op :=
  if H : ∃ J, IsResolvent m h J then H.choose else 0

def operator (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (h t : ℝ) :=
  propagator (resolvent (m h) h) χ h t

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ}

theorem Model.realizes {m : Plane → ℝ} {h c C : ℝ} (L : Model m h c C) :
    resolvent m h = L.J := by
  have H : ∃ J, IsResolvent m h J := ⟨L.J,L.graph_iff⟩
  rw [resolvent,dif_pos H]
  ext f : 1
  exact (H.choose_spec _ _).mp ((L.graph_iff _ _).mpr rfl)

theorem resolves (hs : Smoothing m) : ∀ᶠ h in 𝓝[>] (0:ℝ),
    IsResolvent (m h) h (resolvent (m h) h) ∧ IsSelfAdjoint (resolvent (m h) h) := by
  obtain ⟨c,C,hc,hC,h₁⟩ := hs.1
  filter_upwards [h₁] with h hm
  obtain ⟨L⟩ := exists_model h hc hC hm.1.continuous hm.2
  rw [L.realizes]
  exact ⟨L.graph_iff,(star_eq_adjoint _).trans L.self_J⟩

theorem uncut (hs : Smoothing m) (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hp : tsupport χ ⊆ Ioi 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ U : ℝ → Pair → ℂ, ∀ t,
      Continuous (U t) ∧ Represents (operator m χ h t) (U t) ∧
        ∀ p, ‖U t p‖ ≤ D/h^2 := by
  obtain ⟨c,C,hc',hC,h₁⟩ := hs.1
  obtain ⟨B,hB,h₂⟩ := norm_bound (lift_cont hc) (lift_compact hk)
  refine ⟨1+B*constant c C^2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁] with h hh hm
  have hr : 0 < h := hh
  obtain ⟨L⟩ := exists_model h hc' hC hm.1.continuous hm.2
  obtain ⟨u,hu⟩ := L.read hr
  have hj : IsSelfAdjoint L.J := (star_eq_adjoint _).trans L.self_J
  let A := fun t => propagator L.J (lifted χ) h t
  refine ⟨fun t => kernel (A t) u u,fun t => ⟨hu.continuous_kernel _,?_,?_⟩⟩
  · rw [operator,L.realizes,factor hj hc hk hp]
    simpa only [L.self_J] using hu.represents (A t)
  intro p
  refine (hu.bound_kernel (A t) p).trans ?_
  refine (mul_le_mul_of_nonneg_right (h₂ L.J h t) (sq_nonneg _)).trans ?_
  rw [div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

#print axioms Model.realizes
#print axioms resolves
#print axioms uncut
end Helmholtz.P1S4Resolvent
end
