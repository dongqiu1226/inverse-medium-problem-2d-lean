import HamiltonLimit

/- Section 2, uniformity step for a nontrapping family.
The input is the absence of a trapped half-ray for each medium.
The conclusion uses one time for both signs, every initial time,
every position in the closed ball and every medium in the family. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

def leaves (m : Plane → ℝ) (R : ℝ) : Prop :=
  ∀ X P : ℝ → Plane, solves m X P → energy m X P 0 = 1 →
    ‖X 0‖ ≤ R → ∃ t : ℝ, 0 ≤ t ∧ R < ‖X t‖

variable {S : Set (Plane → ℝ)} {R C : ℝ}

theorem compact_launch {m : ℕ → Plane → ℝ} {X P : ℕ → ℝ → Plane}
    (hm : ∀ i, Coefficient (m i) C)
    (h : ∀ i, solves (m i) (X i) (P i))
    (he : ∀ i, energy (m i) (X i) (P i) 0 = 1)
    (hb : ∀ i, ‖X i 0‖ ≤ R) :
    ∃ p : Plane × Plane, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun i => (X (σ i) 0,P (σ i) 0)) atTop (𝓝 p) := by
  let a := fun i => (X i 0,P i 0)
  have ha (i : ℕ) : a i ∈ closedBall (0:Plane) R ×ˢ closedBall (0:Plane) (C+1) := by
    have hp := (hm i).cp
    have hm' := momentum_square (hm i).diff (hm i).pos (h i) (he i) 0
    have hv : ‖P i 0‖ ≤ C+1 := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [(hm i).upper (X i 0)]
    exact ⟨by simpa [a,mem_closedBall] using hb i,by simpa [a,mem_closedBall] using hv⟩
  obtain ⟨p,_,σ,hσ,ht⟩ :=
    ((isCompact_closedBall (0:Plane) R).prod (isCompact_closedBall (0:Plane) (C+1))).tendsto_subseq ha
  exact ⟨p,σ,hσ,ht⟩

theorem bounded_flight (hc : compactC1 S)
    (hm : ∀ m ∈ S, Coefficient m C) (hf : ∀ m ∈ S, flatOutside m R)
    (hl : ∀ m ∈ S, leaves m R) :
    ∃ N : ℕ, ∀ m ∈ S, ∀ X P : ℝ → Plane, solves m X P → energy m X P 0 = 1 →
      ‖X 0‖ ≤ R → ∀ t : ℝ, (N:ℝ) ≤ t → R < ‖X t‖ := by
  by_contra! h
  choose m hmem X P hx he hb t ht hu using h
  obtain ⟨n,hn,σ,hσ,hconv⟩ := hc m hmem
  obtain ⟨p,τ,hτ,hlim⟩ := compact_launch
    (fun i => hm _ (hmem (σ i))) (fun i => hx (σ i))
    (fun i => he (σ i)) (fun i => hb (σ i))
  have hlong (s : ℝ) (hs : 0 ≤ s) : ∀ᶠ i in atTop, ‖X (σ (τ i)) s‖ ≤ R := by
    obtain ⟨N,hN⟩ := exists_nat_gt s
    filter_upwards [eventually_ge_atTop N] with i hi
    let j := σ (τ i)
    have hj : N ≤ j := (hi.trans (hτ.id_le i)).trans (hσ.id_le _)
    have hsj : s ≤ t j := hN.le.trans
      ((Nat.cast_le.mpr hj).trans (ht j))
    exact ball_segment (hm _ (hmem j)) (hf _ (hmem j)) (hx j) (he j)
      (hb j) (hu j) s ⟨hs,hsj⟩
  obtain ⟨Y,Q,hy,hk,htr⟩ := trapped_limit (hconv.restrict hτ) (hm n hn)
    (fun i => hm _ (hmem (σ (τ i)))) (fun i => hx (σ (τ i)))
    (fun i => he (σ (τ i))) hlim hlong
  obtain ⟨s,hs,hout⟩ := hl n hn Y Q hy hk (htr 0 le_rfl)
  exact (not_lt_of_ge (htr s hs)) hout

theorem solves.translate {m : Plane → ℝ} {X P : ℝ → Plane} (h : solves m X P)
    (s : ℝ) : solves m (fun t => X (t+s)) (fun t => P (t+s)) := by
  intro t
  obtain ⟨hx,v,hv,hi⟩ := h (t+s)
  have ht := (hasDerivAt_id' t).add_const s
  refine ⟨?_,v,?_,hi⟩
  · simpa [Function.comp_def] using hx.scomp t ht
  · simpa [Function.comp_def] using hv.scomp t ht

theorem uniform_no_return (hc : compactC1 S)
    (hm : ∀ m ∈ S, Coefficient m C) (hf : ∀ m ∈ S, flatOutside m R)
    (hl : ∀ m ∈ S, leaves m R) :
    ∃ T : ℝ, 0 < T ∧ ∀ m ∈ S, ∀ X P : ℝ → Plane, solves m X P →
      ∀ s t : ℝ, energy m X P s = 1 → ‖X s‖ ≤ R → T ≤ |t-s| → R < ‖X t‖ := by
  obtain ⟨N,hN⟩ := bounded_flight hc hm hf hl
  refine ⟨(N:ℝ)+1,by positivity,?_⟩
  intro m hmem X P h s t he hs ht
  have hE (u : ℝ) : energy m X P u = 1 :=
    (energy_conserved (hm m hmem).diff (hm m hmem).pos h s u).trans he
  have ho (a b : ℝ) (ha : ‖X a‖ ≤ R) (hab : (N:ℝ) ≤ b-a) : R < ‖X b‖ := by
    have he' : energy m (fun r => X (r+a)) (fun r => P (r+a)) 0 = 1 := by
      simpa only [energy,zero_add] using hE a
    simpa only [sub_add_cancel] using hN m hmem _ _ (h.translate a) he'
      (by simpa only [zero_add] using ha) (b-a) hab
  rcases le_total s t with hst|hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at ht
    exact ho s t hs (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.mpr hst)] at ht
    by_contra! ht'
    exact (not_lt_of_ge hs) (ho t s ht' (by linarith))

#print axioms compact_launch
#print axioms bounded_flight
#print axioms solves.translate
#print axioms uniform_no_return
end Helmholtz.Concentration.Virial
end
