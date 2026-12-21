import Helmholtz.GeneratorScales

/-!
Lemma 6.3, lines 2286–2296, 2575–2583. Class C.
Low range k ≤ N. Differentiate the true field pairing using only the
outgoing resolvent identity. This avoids any small-h claim for bounded k.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Helmholtz.Instability.GeneratorScales
open Original

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set ℝ} {b k C N : ℝ} {m : ℕ}

def directCost (m : ℕ) (C : ℝ) := (2:ℝ)^m * C * fieldCost m C ^ 2

theorem direct_jet (G : ℝ → Action V) (Q M : Action V) (I : V)
    (pair : V →L[ℝ] V →L[ℝ] H) (hpair : ∀ u v, ‖pair u v‖ ≤ ‖u‖ * ‖v‖)
    {B : ℝ → H} (hC : 1 ≤ C) (hk : 1 ≤ k) (hU : IsOpen U) (hb : b ∈ U)
    (hG : ∀ t ∈ U, ∀ s ∈ U, ∀ x, G s x - G t x = (s-t) • G t (Q (G s x)))
    (res : ‖G b‖ ≤ C*k) (hQ : ‖Q‖ ≤ C) (hM : ‖M + b • Q‖ ≤ C) (hI : ‖I‖ ≤ C)
    (green : ∀ t ∈ U, B t = (k^2 : ℝ) • pair (total G Q M I t) (Q (total G Q M I t))) :
    Jet U b m k (directCost m C * k^4) B := by
  have hc := zero_le_one.trans hC
  have hf := total_jet (m := m) G Q M I hC hk hU hb hG res hQ hM hI
  have hq := hf.linear hU hb Q hc (fun u =>
    (Q.le_opNorm u).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))
  have hp := product_jet pair hpair hU hb hf hq
  let L := (k^2 : ℝ) • ContinuousLinearMap.id ℝ H
  have hl : ∀ u, ‖L u‖ ≤ k^2 * ‖u‖ := by
    intro u
    change ‖(k^2 : ℝ) • u‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg k)]
  have h := hp.linear hU hb L (sq_nonneg k) hl
  rw [show directCost m C * k^4 =
    k^2 * (2^m * (fieldCost m C * k * (C * (fieldCost m C * k)))) by
      unfold directCost; ring]
  exact h.congr hU hb green

theorem direct_low {B : ℝ → H} (hk : 1 ≤ k) (hkN : k ≤ N)
    (h : Jet U b m k (directCost m C * k^4) B) :
    ‖iteratedDeriv m B b‖ ≤ directCost m C * k^(3/2:ℝ) * N^(m+4) := by
  have h0 := zero_lt_one.trans_le hk
  have hc := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h.base) (by positivity : 0 < k^4)
  refine (h.size m le_rfl).trans ?_
  rw [mul_assoc, ← pow_add, Nat.add_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hkN _) hc).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc
      (Real.one_le_rpow hk (by norm_num))) (pow_nonneg (h0.le.trans hkN) _))

#print axioms directCost
#print axioms direct_jet
#print axioms direct_low
end Helmholtz.Instability.GeneratorScales

