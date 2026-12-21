import WFA0Propagation

/-! Lemma 4.2. Arbitrary powers of the physical resolvent may be
extracted on the left with a bounded remainder, uniformly in time.
The zero-order row budget follows without extra graph estimates. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed Helmholtz.P1S4Calculus
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile
open scoped ContDiff InnerProduct
namespace Helmholtz.WFA0

theorem extract (n : ℕ) {χ : ℝ → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hp : tsupport χ ⊆ Ioi 0) {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ J : Op, IsSelfAdjoint J → ‖J‖ ≤ R → ∀ h t : ℝ,
      ∃ V : Op, propagator J χ h t = J^n * V ∧ ‖V‖ ≤ C := by
  induction n generalizing χ with
  | zero =>
    obtain ⟨C,hC,h⟩ := norm_bound hc hk
    exact ⟨C,hC,fun J _ _ a t => ⟨_,by rw [pow_zero,one_mul],h J a t⟩⟩
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih (lift_cont hc) (lift_compact hk) (lift_pos hp)
    refine ⟨C*R,by positivity,?_⟩
    intro J hj hr a t
    obtain ⟨V,he,hv⟩ := h J hj hr a t
    refine ⟨V*J,?_,(norm_mul_le _ _).trans (mul_le_mul hv hr (norm_nonneg _) hC.le)⟩
    rw [factor hj hc hk hp,he,pow_succ']
    simp only [mul_assoc]

theorem read_right {B : Op} {u : Plane → State} {D : ℝ} (hu : Read B u D) (V : Op) :
    Read (B*V) (fun x => (V†) (u x)) (‖V‖*D) := by
  refine ⟨(V†).continuous.comp hu.continuous,?_,?_⟩
  · intro x
    refine ((V†).le_opNorm (u x)).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left (hu.bound x) (norm_nonneg _)
  intro f
  filter_upwards [hu.acts (V f)] with x hx
  change B (V f) x = _
  rw [hx,adjoint_inner_left]

theorem read_band {m : ℝ → Plane → ℝ} (hs : Smoothing m)
    {χ : ℝ → ℝ} (H : Profile χ) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, ∃ u,
      Read (operator m χ h t) u (D/h) := by
  obtain ⟨c,C,hc,hC,h₁⟩ := hs.1
  obtain ⟨A,hA,h₂⟩ := extract 1 H.smooth.continuous H.compact H.positive (div_pos hC hc)
  have hnon := constant_nonneg hc C
  refine ⟨1 + A*constant c C,by positivity,?_⟩
  filter_upwards [h₁,self_mem_nhdsWithin] with h hm hh t
  have hpos : 0 < h := hh
  obtain ⟨L⟩ := exists_model h hc hC hm.1.continuous hm.2
  obtain ⟨u,hu⟩ := L.read hpos
  have hj : IsSelfAdjoint L.J := (star_eq_adjoint _).trans L.self_J
  obtain ⟨V,hv,hv'⟩ := h₂ L.J hj L.norm_J h t
  rw [operator,L.realizes,hv,pow_one]
  refine ⟨_,(read_right hu V).enlarge ?_⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hv' hnon).trans
    (le_add_of_nonneg_left zero_le_one)) hpos.le

#print axioms extract
#print axioms read_right
#print axioms read_band
end Helmholtz.WFA0
end
