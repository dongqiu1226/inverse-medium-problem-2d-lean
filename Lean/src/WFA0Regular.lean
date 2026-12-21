import WFA0Factor

/-! Lemma 4.2. Separate fixed-h local smoothness from the uniform
finite-order estimates on powers of the physical resolvent. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed Helmholtz.P1S4Calculus
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile
open scoped ContDiff InnerProduct
namespace Helmholtz.WFA0

theorem unique_read {B : Op} {u v : Plane → State} {D : ℝ} (hu : Read B u D)
    (hv : Continuous v) (he : ∀ f : State, ⇑(B f) =ᵐ[volume] fun x => inner ℂ (v x) f) :
    u = v := by
  funext x
  apply ext_inner_right ℂ
  intro f
  have h : (fun y => inner ℂ (u y) f) = (fun y => inner ℂ (v y) f) :=
    Measure.eq_of_ae_eq ((hu.acts f).symm.trans (he f))
      (hu.continuous.inner (𝕜:=ℂ) continuous_const) (hv.inner (𝕜:=ℂ) continuous_const)
  exact congrFun h x

def PowerRows (m : ℝ → Plane → ℝ) :=
  ∀ N : ℕ, ∃ n : ℕ, ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u : Plane → State,
    ContDiff ℝ N u ∧
    (∀ f : State, ⇑((P1S4Resolvent.resolvent (m h) h ^ n) f) =ᵐ[volume] fun x => inner ℂ (u x) f) ∧
    ∀ j ≤ N, ∀ z, ‖iteratedFDeriv ℝ j u z‖ ≤ D*(h^(j+1))⁻¹

theorem band_rows {m : ℝ → Plane → ℝ} (hs : Smoothing m)
    (hp : PowerRows m) {η : ℝ → ℝ} (H : Profile η)
    (hreg : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u, Realization (operator m η h 0) u) :
    Rows (fun h => operator m η h 0) := by
  intro N
  obtain ⟨n,D,hD,h₁⟩ := hp N
  obtain ⟨c,C,hc,hC,h₂⟩ := hs.1
  obtain ⟨A,hA,h₃⟩ := extract n H.smooth.continuous H.compact H.positive (div_pos hC hc)
  refine ⟨A*D,by positivity,?_⟩
  filter_upwards [h₁,h₂,hreg] with h hu hm hr
  obtain ⟨u,hu,he,hd⟩ := hu
  obtain ⟨v,hv⟩ := hr
  obtain ⟨L⟩ := exists_model h hc hC hm.1.continuous hm.2
  have hj : IsSelfAdjoint L.J := (star_eq_adjoint _).trans L.self_J
  obtain ⟨V,hV,hB⟩ := h₃ L.J hj L.norm_J h 0
  have hu' : Read (P1S4Resolvent.resolvent (m h) h ^ n) u (D*(h^(0+1:ℕ))⁻¹) := by
    refine ⟨hu.continuous,?_,he⟩
    intro z
    simpa only [norm_iteratedFDeriv_zero] using hd 0 (Nat.zero_le _) z
  have hr := read_right hu' V
  rw [L.realizes,← hV] at hr
  have hv' := hv.acts
  rw [operator,L.realizes] at hv'
  have heq := unique_read hr hv.smooth.continuous hv'
  refine ⟨v,hv,?_⟩
  intro j hj z
  rw [← heq]
  have ha : ‖(V†).restrictScalars ℝ‖ ≤ A := by
    rw [norm_restrictScalars,adjoint.norm_map]
    exact hB
  refine (((V†).restrictScalars ℝ).norm_iteratedFDeriv_comp_left
    (hu.contDiffAt (x:=z)) (n:=j) (by exact_mod_cast hj)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul ha (hd j hj z) (norm_nonneg _) hA.le

#print axioms unique_read
#print axioms band_rows
end Helmholtz.WFA0
end

