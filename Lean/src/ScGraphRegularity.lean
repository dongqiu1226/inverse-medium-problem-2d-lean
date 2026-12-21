import ScEnergyKernel

/-!
Lemma 4.2, lines 815 and 893–896. Positive energy regularity
from the actual graph. Instead of assuming uniform elliptic
equivalence, use the exact free multiplier identity and the
Sobolev multiplier bounds for the two scalar square roots.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


def orderSymbol (h : ℝ) (j : ℕ) (ξ : Plane) := (1+‖scaled h ξ‖^2)^j

def orderMass (h : ℝ) (j : ℕ) (u : Signal) (r : ℝ) : Prop :=
  ∃ v : Signal, ‖v‖ ≤ r ∧ ∀ᵐ ξ ∂(volume : Measure Plane),
    v ξ = (orderSymbol h j ξ : ℂ) * physical u ξ

def preservesOrder (h : ℝ) (j : ℕ) (A : Op) (D : ℝ) : Prop :=
  ∀ u r, orderMass h j u r → orderMass h j (A u) (D*r)

variable {h r s D : ℝ} {j m : ℕ} {u v : Signal}

theorem order_zero (h : ℝ) (u : Signal) : orderMass h 0 u ‖u‖ := by
  refine ⟨physical u,(physical.norm_map _).le,?_⟩
  filter_upwards with ξ
  simp [orderSymbol]

theorem order_increase (hu : orderMass h j u r) (hrs : r ≤ s) :
    orderMass h j u s := by
  obtain ⟨w,hw,he⟩ := hu
  exact ⟨w,hw.trans hrs,he⟩

theorem order_to_mass (hu : orderMass h (2*(m+1)) u r) : SobolevMass m h u r := by
  obtain ⟨v,hv,he⟩ := hu
  refine ⟨v,hv,?_⟩
  filter_upwards [he] with ξ hx
  rw [hx,orderSymbol,bessel,one_div,inv_pow,inv_pow,inv_inv,
    Nat.mul_comm 2 (m+1),pow_mul]

/-- The free graph has multiplier |2πhξ|², including the exact
normalization in the lower-order term. -/
theorem gain_two (hf : free h u v)
    (hu : orderMass h j u r) (hv : orderMass h j v s) :
    orderMass h (j+1) u (r+s) := by
  obtain ⟨x,hx,hx'⟩ := hu
  obtain ⟨y,hy,hy'⟩ := hv
  refine ⟨x+y,(norm_add_le _ _).trans (add_le_add hx hy),?_⟩
  change spectralGraph physical (fun ξ ↦ ‖scaled h ξ‖^2) u v at hf
  filter_upwards [hf,hx',hy',Lp.coeFn_add x y] with ξ he ha hb hc
  rw [hc,Pi.add_apply,ha,hb,he]
  unfold orderSymbol
  rw [pow_succ (1+‖scaled h ξ‖^2) j]
  push_cast
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {Λ : ℝ} {Q : Op}
variable {n : Plane → ℝ}

def ellipticCost (D Λ : ℝ) (j : ℕ) := (D^2*(1+Λ))^j

theorem gain_on_band (p : Weights n) (hn : ∀ x, 0 < n x)
    (rep : ∀ x y, operator p h x y ↔ spectralGraph Φ E x y)
    (clip : Mult Φ (clipped E Λ) Q) (hQ : ‖Q‖ ≤ Λ) (hD : 0 ≤ D)
    (j : ℕ)
    (hB : ∀ i ≤ j, preservesOrder h i p.B D)
    (hT : ∀ i ≤ j, preservesOrder h i p.T D)
    (u : Signal) (hu : InBand Φ E Λ u) :
    orderMass h j u (ellipticCost D Λ j * ‖u‖) := by
  have hΛ := (norm_nonneg _).trans hQ
  induction j generalizing u with
  | zero => simpa [ellipticCost] using order_zero h u
  | succ j ih =>
    have hp : 0 ≤ ellipticCost D Λ j := by unfold ellipticCost; positivity
    have hB' (i : ℕ) (hi : i ≤ j) := hB i (hi.trans (Nat.le_succ _))
    have hT' (i : ℕ) (hi : i ≤ j) := hT i (hi.trans (Nat.le_succ _))
    have hx := ih hB' hT' u hu
    have hy := ih hB' hT' (Q u) (band_map clip hu)
    have hy' := order_increase hy
      (mul_le_mul_of_nonneg_left (energy_op_bound hQ u) hp)
    have hfree : free h (p.B u) (p.T (Q u)) :=
      (rep _ _).mpr (in_band_graph clip hu)
    have hz := gain_two hfree (hB' j le_rfl _ _ hx) (hT' j le_rfl _ _ hy')
    have hz' := hT (j+1) le_rfl _ _ hz
    rw [root_inverse p hn] at hz'
    refine order_increase hz' (le_of_eq ?_)
    unfold ellipticCost
    rw [pow_succ _ j]
    ring

theorem actual_regularity (p : Weights n) (hn : ∀ x, 0 < n x)
    (rep : ∀ x y, operator p h x y ↔ spectralGraph Φ E x y)
    (clip : Mult Φ (clipped E Λ) Q) (hQ : ‖Q‖ ≤ Λ) (hD : 0 ≤ D)
    (hB : ∀ i ≤ 2*(m+1), preservesOrder h i p.B D)
    (hT : ∀ i ≤ 2*(m+1), preservesOrder h i p.T D) :
    EnergyRegular Φ E Λ h m (ellipticCost D Λ (2*(m+1))) :=
  fun u hu ↦ order_to_mass (gain_on_band p hn rep clip hQ hD _ hB hT u hu)

#print axioms order_zero
#print axioms order_increase
#print axioms order_to_mass
#print axioms gain_two
#print axioms gain_on_band
#print axioms actual_regularity

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
