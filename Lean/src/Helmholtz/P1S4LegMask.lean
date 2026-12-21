import Helmholtz.P1S4Insert

/-! Lemma 4.7, C. Uniform mask errors for the genuine
adjoint propagator in each endpoint variable. The bound uses
only the uncut L² operator norm and the physical cutoff row norm. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mask Helmholtz.P1S4RawProp
open Helmholtz.P1S4Profile Helmholtz.P1S4Resolvent Helmholtz.P1S4Calculus
open scoped Real SchwartzMap ComplexConjugate InnerProduct
namespace Helmholtz.P1S4Actual

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b c : Symbol}
variable {β : 𝓢(Plane,ℂ)} {δ h : ℝ}

theorem Pure.row_norm (hb : Pure b) :
    ∃ B : ℝ, 0 < B ∧ ∀ h > 0, ∀ x, ‖fixedRow b h x‖ ≤ B/h := by
  obtain ⟨A,R,ha⟩ := budget hb.smooth hb.compact
  have hp := ha.pos
  have hr := ha.radius
  have hu := P1S4Mean.unit_pos
  refine ⟨A*R*Real.sqrt P1S4Mean.unitArea,by positivity,?_⟩
  intro h hh x
  rw [fixed_row ha hh]
  exact packet_norm ha hh x

theorem side_formula (hb : Pure b) (hh : 0 < h) (m : ℝ → Plane → ℝ) (c : Symbol)
    (χ : ℝ → ℝ) (t : ℝ) (x : Plane) :
    side (physical m b c χ) h t x = fun y =>
      conj (series (lift b) h (operator m χ h t (fixedRow c h x)) y) := by
  funext y
  rw [side,physical,P1S4Embed.kernel,hb.pairs hh]

theorem hub_formula (hc : Pure c) (hh : 0 < h) (m : ℝ → Plane → ℝ) (b : Symbol)
    (χ : ℝ → ℝ) (t : ℝ) (y : Plane) :
    (fun u => hub (physical m b c χ) h t u y) =
      series (lift c) h (((operator m χ h t)†) (fixedRow b h y)) := by
  funext u
  rw [hub,physical,P1S4Embed.kernel,inner_conj_symm,← adjoint_inner_right,hc.pairs hh]

theorem side_error (hb : Pure b) (hc : Pure c) (H : Profile χ)
    (hg : Plateau b β δ) (hd : 0 < δ) (hr : ∀ ξ, conj (β ξ) = β ξ) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h > 0, ∀ t x y,
      ‖input (mask β h) (side (physical m b c χ) h t x) y -
        side (physical m b c χ) h t x y‖ ≤ D*h^N := by
  obtain ⟨B,hB,h₁⟩ := norm_bound H.smooth.continuous H.compact
  obtain ⟨A,hA,h₂⟩ := hc.row_norm
  obtain ⟨D,hD,h₃⟩ := P1S4Actual.insert hb hg hd (N+1)
  refine ⟨D*B*A,by positivity,?_⟩
  intro h hh t x y
  rw [side_formula hb hh,input_conj hr,← map_sub,RCLike.norm_conj]
  refine (h₃ _ hh _ y).trans ?_
  have ha : ‖operator m χ h t‖ ≤ B := h₁ _ h t
  exact (mul_le_mul_of_nonneg_left ((le_opNorm _ _).trans
    (mul_le_mul ha (h₂ h hh x) (norm_nonneg _) hB.le))
    (by positivity : 0 ≤ D*h^(N+1))).trans_eq (by rw [pow_succ]; field_simp)

theorem hub_error (hb : Pure b) (hc : Pure c) (H : Profile χ)
    (hg : Plateau c β δ) (hd : 0 < δ) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h > 0, ∀ t x y,
      ‖left (mask β h) (hub (physical m b c χ) h t) x y -
        hub (physical m b c χ) h t x y‖ ≤ D*h^N := by
  obtain ⟨B,hB,h₁⟩ := norm_bound H.smooth.continuous H.compact
  obtain ⟨A,hA,h₂⟩ := hb.row_norm
  obtain ⟨D,hD,h₃⟩ := P1S4Actual.insert hc hg hd (N+1)
  refine ⟨D*B*A,by positivity,?_⟩
  intro h hh t x y
  rw [left,hub_formula hc hh,congrFun (hub_formula hc hh m b χ t y) x]
  refine (h₃ _ hh _ x).trans ?_
  have ha : ‖(operator m χ h t)†‖ ≤ B := by
    rw [← star_eq_adjoint,norm_star]
    exact h₁ _ h t
  exact (mul_le_mul_of_nonneg_left ((le_opNorm _ _).trans
    (mul_le_mul ha (h₂ h hh y) (norm_nonneg _) hB.le))
    (by positivity : 0 ≤ D*h^(N+1))).trans_eq (by rw [pow_succ]; field_simp)

#print axioms Pure.row_norm
#print axioms side_formula
#print axioms hub_formula
#print axioms side_error
#print axioms hub_error
end Helmholtz.P1S4Actual
end
