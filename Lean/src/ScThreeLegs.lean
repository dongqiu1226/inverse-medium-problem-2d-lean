import ScBrokenFlight

/-!
Lemma 4.7, lines 1174–1195. At the middle multiplication
the phase imposes a momentum difference. At the final test
the two input momenta add. This proof treats the perturbed
flow constraint, without any microlocal decay hypothesis.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


def sampledEnergy (m : Fn) (z : Phase) : ℝ := ‖z.2‖^2/m z.1

def tests (Z : Set Phase) (T : ℝ) : Set Flight :=
  Z ×ˢ (Icc (-T) T ×ˢ (Icc 0 T ×ˢ Icc (-T) T))

def residual (L R : Phase) : ℝ :=
  max (dist L.1 R.1) ‖L.2 + R.2‖

variable {m : Fn} {Z : Set Phase}

theorem test_gap (hf : CompleteFlow m) (hd : Differentiable ℝ m)
    (hm : ∀ x, 0 < m x) (hZ : IsCompact Z) (he : ∀ z ∈ Z, 0 < sampledEnergy m z)
    (T : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ Q ∈ tests Z T, ∀ L R,
      broken m d Q L R → d ≤ dist L.1 R.1 ∨ d ≤ ‖L.2 + R.2‖ := by
  have hk : IsCompact (tests Z T) :=
    hZ.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let F := fun b : Flight × Phase × Phase ↦ residual b.2.1 b.2.2
  have hc : Continuous F := by unfold F residual; fun_prop
  have hp (q : Flight) (hq : q ∈ tests Z T) (z : Ray) (hz : actual m z)
      (hi : z 0 = q.1) : 0 < F (q,z (q.2.1+q.2.2.1),z q.2.2.2) := by
    have hpos : 0 < sampledEnergy m (z 0) := by rw [hi]; exact he q.1 hq.1
    let u := q.2.1 + q.2.2.1
    let v := q.2.2.2
    change 0 < max (dist (z u).1 (z v).1) ‖(z u).2+(z v).2‖
    by_cases h : (z u).1 = (z v).1
    · exact lt_max_of_lt_right (return_momenta hf.2.1 hd hm hz hpos h).2
    · exact lt_max_of_lt_left (dist_pos.mpr h)
  obtain ⟨d,hp',hu⟩ := robust_test hf hk F hc hp
  exact ⟨d,hp',fun q hq L R hb ↦ le_max_iff.mp (hu q hq L R hb)⟩

/-- Keep the three small scales independent. The box multiplier
loss C r is counted before comparing with the fixed separation.
There is no lower bound on r, ε or δ₀. -/
theorem no_three_legs (hf : CompleteFlow m) (hd : Differentiable ℝ m)
    (hm : ∀ x, 0 < m x) (hZ : IsCompact Z) (he : ∀ z ∈ Z, 0 < sampledEnergy m z)
    (T C : ℝ) (hC : 0 ≤ C) :
    ∃ d b : ℝ, 0 < d ∧ 0 < b ∧
      ∀ r ε δ₀ : ℝ, r ≤ b → ε ≤ b → δ₀ ≤ b →
      ∀ Q ∈ tests Z T, ∀ a c : Fn, C1Close a m d → C1Close c m d →
      ContDiff ℝ 1 a → ContDiff ℝ 1 c →
      ∀ x y w : Ray, actual a x → actual c y → actual a w →
      dist (x 0) Q.1 ≤ d → dist (y 0) Q.1 ≤ d →
      dist (w 0).1 (x Q.2.1).1 ≤ C*r →
      ‖(w 0).2 - (x Q.2.1).2‖ ≤ 2*ε+δ₀+C*r →
      dist (w Q.2.2.1).1 (y Q.2.2.2).1 ≤ C*r →
      ‖(w Q.2.2.1).2 + (y Q.2.2.2).2‖ ≤ 2*ε+δ₀+C*r → False := by
  obtain ⟨d,hp,h⟩ := test_gap hf hd hm hZ he T
  let b := d/(4+C)
  have hb : 0 < b := by unfold b; positivity
  have hu : (4+C)*b = d := by
    unfold b
    field_simp [(by positivity : (4:ℝ)+C ≠ 0)]
  refine ⟨d,b,hp,hb,?_⟩
  intro r ε δ₀ hr he' hδ Q hQ a c ha hc hda hdc x y w hx hy hw hi hj h0 h1 h2 h3
  have hcr := mul_le_mul_of_nonneg_left hr hC
  have hs : C*r < d := by linarith only [hu,hcr,hb]
  have hmom : 2*ε+δ₀+C*r < d := by linarith only [hu,hcr,hb,he',hδ]
  have hmid : dist (w 0) (x Q.2.1) ≤ d := by
    rw [Prod.dist_eq]
    apply max_le (h0.trans hs.le)
    rw [dist_eq_norm]
    exact h1.trans hmom.le
  have hb' : broken m d Q (w Q.2.2.1) (y Q.2.2.2) :=
    ⟨a,c,a,x,y,w,ha,hc,ha,hda,hdc,hda,hx,hy,hw,hi,hj,hmid,
      by rw [dist_self]; exact hp.le,by rw [dist_self]; exact hp.le⟩
  exact (h Q hQ _ _ hb').elim (h2.trans_lt hs).not_ge (h3.trans_lt hmom).not_ge

#print axioms test_gap
#print axioms no_three_legs

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
