import GeArcAdjacent

/-!
Lemma 5.6, lines 1820–1829. Classification C.
First derivatives are close on the physical radius scale. Second
derivatives only have to be bounded separately. The actual angular
phase has four derivatives, the reference may have five.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R α β b M ρ x : ℝ} {A B F G : Trace}

def nearJetCost (R α β M : ℝ) :=
  amplitudeCost α M * (2 + shiftCost R α β M)

theorem Morse.close_pair (p q : Morse R α β) (ha : 0 < α) (hr : 0 < ρ)
    (hx : x ∈ win R α) (hf : Whole R F) (hg : Whole R G) (hB : Whole R B)
    (hp : (fun t ↦ (F t).v) = p.h) (hq : (fun t ↦ (G t).v) = q.h)
    (hc : TraceBound R M G) (hd : TraceBound R M B)
    (hs : Nearby R M ρ F G) (ht : Nearby R M ρ A B) :
    Match False (Sample.uniform (amplitudeCost α M))
      ((1+shiftCost R α β M)*ρ)
      (pull A (speed F) p.inv x) (pull B (speed G) q.inv x) := by
  have hh (t : ℝ) (ht' : t ∈ zone R) : Coupled M ρ (p.h t) (q.h t) := by
    rw [← hp,← hq]
    exact (hs _ ht').1
  have hw := p.inverse_shift q ha hr.le hh hx
  have hu : ρ+|p.inv x - q.inv x| ≤ (1+shiftCost R α β M)*ρ := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl hw
  have hv := (p.at_inv ha hx).1
  have hz := (q.at_inv ha hx).1
  refine matched_pull p q ha ((add_nonneg hr.le (abs_nonneg _)).trans hu)
    hx hx hf hg hp hq ?_ (ht.drift hB hd hv hz hu)
  intro t ht'
  refine hs.drift hg hc (inside hv ht') (inside hz ht') ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg ht'.1]
  exact (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ht'.2)).trans hu

theorem Morse.weak (p q : Morse R α β) (hR : 0 < R) (ha : 0 < α) (hb : 0 < b)
    (hu : b < R*Real.sqrt α) (hr : 0 < ρ)
    (hf : Whole R F) (hg : Whole R G) (hA : Whole R A) (hB : Whole R B)
    (hp : (fun t ↦ (F t).v) = p.h) (hq : (fun t ↦ (G t).v) = q.h)
    (h₁ : TraceBound R M F) (h₂ : TraceBound R M A)
    (hc : TraceBound R M G) (hd : TraceBound R M B)
    (hs : Nearby R M ρ F G) (ht : Nearby R M ρ A B)
    (he : Vanish A (p.inv (-b))) (he' : Vanish A (p.inv b))
    (hj : Vanish B (q.inv (-b))) (hj' : Vanish B (q.inv b)) :
    Weak ((p.amplitude ha hu hf hp hA he he').sub
      (q.amplitude ha hu hg hq hB hj hj')) (nearJetCost R α β M) ρ := by
  have hz : (0:ℝ) ∈ sym b := ⟨neg_nonpos.mpr hb.le,hb.le⟩
  have hl (x : ℝ) (hx : x ∈ sym b) :=
    p.close_pair q ha hr (window_inside hu hx) hf hg hB hp hq hc hd hs ht
  have hm : 0 ≤ M := (abs_nonneg _).trans (hc 0 ⟨neg_lt_zero.mpr hR,hR⟩).1
  have hβ := p.beta_pos ha (window_inside hu hz)
  have hK : 0 ≤ shiftCost R α β M := by unfold shiftCost Stretch sqrtCost; positivity
  have hM : 0 ≤ amplitudeCost α M := (hl 0 hz).1.nonneg
  have h₃ : amplitudeCost α M*((1+shiftCost R α β M)*ρ) ≤ nearJetCost R α β M * ρ := by
    unfold nearJetCost
    nlinarith only [mul_nonneg hM hr.le]
  refine ⟨(hl 0 hz).1.2.2.trans h₃,?_⟩
  intro x hx
  have hw := window_inside hu hx
  refine ⟨?_,(hl x hx).2.1.2.2.trans h₃⟩
  exact (abs_sub _ _).trans ((add_le_add (pull_size p ha hw hf hp h₁ h₂)
    (pull_size q ha hw hg hq hc hd)).trans
    (by unfold nearJetCost; nlinarith only [mul_nonneg hM hK]))

#print axioms Morse.close_pair
#print axioms Morse.weak
end Helmholtz.Simple.FiniteMorse.RealArc
end
