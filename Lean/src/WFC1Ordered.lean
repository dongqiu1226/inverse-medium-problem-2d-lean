import Helmholtz.BornCancellation

/-! Section 6.2. Apply sign cancellation AFTER the ordered HS reduction.
Unlike Patch.Steps, no hypothesis concerns a reversed step, even for
profiles in the abstract orbit. Adapted from Patch.walk_error. -/
noncomputable section
namespace Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Visits
open scoped Classical
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Directed (r n : ℕ) (rev : Bool) (G : X →L[ℝ] X)
    (P : ℕ → X →L[ℝ] X) (B : X →L[ℝ] ℂ) (u : X) (seed : Y)
    (L : ℕ → Y → X) (D J : Y → Y) (endValue : Y → ℂ) (ε : ℝ) : Prop where
  incoming : ∀ i < 2^r, ‖P i u - sgn r i • L i seed‖ ≤ ε
  detector : ∀ i < 2^r, ∀ y, Orbit seed D J n y → ‖B (L i y) - endValue y‖ ≤ ε
  transition : ∀ m < n, ∀ y, Orbit seed D J m y → ∀ i < 2^r, ∀ j < 2^r,
    follows rev i j → ‖P j (G (L i y)) - sgn r j • L j (step D J i j y)‖ ≤ ε

variable {r n : ℕ} {rev : Bool} {D J : Y → Y} {endValue : Y → ℂ}
    {G : X →L[ℝ] X} {P : ℕ → X →L[ℝ] X} {B : X →L[ℝ] ℂ}
    {u : X} {seed : Y} {L : ℕ → Y → X} {K ε : ℝ}

theorem ordered_error (hK : 1 ≤ K) (hε : 0 ≤ ε) (hb : ‖B‖ ≤ K)
    (hp : ∀ i < 2^r, ‖(P i).comp G‖ ≤ K)
    (h : Directed r n rev G P B u seed L D J endValue ε)
    (i : ℕ) (hi : i < 2^r) (js : List ℕ) (hj : ∀ j ∈ js, j < 2^r)
    (m : ℕ) (hlen : m + js.length = n) (y : Y) (hy : Orbit seed D J m y)
    (hs : (i::js).Pairwise (follows rev)) :
    ‖remaining G P B js (L i y) - signsOf r js • walk rev D J endValue i js y‖ ≤
      (js.length + 1 : ℝ) * (K^(n+1) * ε) := by
  have hk := zero_le_one.trans hK
  have hε' : ε ≤ K^(n+1) * ε := le_mul_of_one_le_left hε (one_le_pow₀ hK)
  induction js generalizing i y m with
  | nil =>
    have hm : m = n := by simpa using hlen
    subst m
    simpa [remaining,walk,signsOf] using (h.detector i hi y hy).trans hε'
  | cons j js ih =>
    obtain ⟨hfirst,hrest⟩ := List.pairwise_cons.mp hs
    have hij := hfirst j (by simp)
    have hj₀ := hj j (by simp)
    have hj' : ∀ l ∈ js, l < 2^r := fun l hl => hj l (by simp [hl])
    have hn : m < n := by simp only [List.length_cons] at hlen; omega
    let T := remaining G P B js
    have ht : ‖T‖ ≤ K^(n+1) :=
      (remaining_bound hK hb hp js hj').trans
        (pow_le_pow_right₀ hK (by simp only [List.length_cons] at hlen; omega))
    let w := P j (G (L i y))
    let z := sgn r j • L j (step D J i j y)
    have he : ‖T w - T z‖ ≤ K^(n+1) * ε := by
      rw [← map_sub]
      exact (T.le_opNorm _).trans
        (mul_le_mul ht (h.transition m hn y hy i hi j hj₀ hij) (norm_nonneg _) (by positivity))
    have hy' : Orbit seed D J (m+1) (step D J i j y) := by
      unfold step
      split
      · exact .stay hy
      · exact .jump hy
    have hh := ih j hj₀ hj' (m+1) (by simp only [List.length_cons] at hlen; omega)
      _ hy' hrest
    have hr : ‖T z - signsOf r (j::js) • walk rev D J endValue i (j::js) y‖ ≤
        (js.length + 1 : ℝ) * (K^(n+1) * ε) := by
      unfold z
      rw [map_zsmul,walk,if_pos hij,show signsOf r (j::js) =
        sgn r j * signsOf r js by simp [signsOf],mul_smul,← smul_sub]
      rcases sign_unit r j hj₀ with he' | he' <;>
        simpa only [he',T,neg_smul,one_smul,norm_neg] using hh
    change ‖T w - _‖ ≤ _
    refine (split_error (T w) (T z) _).trans ((add_le_add he hr).trans ?_)
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem ordered_sum (hK : 1 ≤ K) (hε : 0 ≤ ε) (hb : ‖B‖ ≤ K)
    (hp : ∀ i < 2^r, ‖(P i).comp G‖ ≤ K)
    (h : Directed r n rev G P B u seed L D J endValue ε)
    (ho : (n+1)%2 = 1) (hn : n+1 < 2*r) :
    ‖∑ xs ∈ (allVisits (2^r) (n+1)).toFinset.filter
      (fun xs => xs.Pairwise (follows rev)), term G P B u xs‖ ≤
      (↑((2^r)^(n+1) : ℕ) : ℝ) * (((n : ℝ) + 2) * (K^(n+1) * ε)) := by
  have hk := zero_le_one.trans hK
  let W := fun xs : List ℕ => if xs.Pairwise (follows rev) then term G P B u xs else 0
  rw [Finset.sum_filter,List.sum_toFinset _ (nodup_allVisits _ _)]
  refine single_path_bound ho hn (derive_expansion rev D J endValue r (n+1) seed W) ?_
  intro xs hxs
  by_cases hs : xs.Pairwise (follows rev)
  · simp only [W,if_pos hs]
    obtain ⟨hlen, hi⟩ := (mem_allVisits _ _ _).mp hxs
    cases xs with
    | nil => simp at hlen
    | cons i js =>
      have hj : js.length = n := by simpa using hlen
      have hj' : ∀ j ∈ js, j < 2^r := fun j hh => hi j (by simp [hh])
      have hi' := hi i (by simp)
      let T := remaining G P B js
      have ht : ‖T‖ ≤ K^(n+1) := by simpa [hj,T] using remaining_bound hK hb hp js hj'
      have he : ‖T (P i u) - T (sgn r i • L i seed)‖ ≤ K^(n+1) * ε := by
        rw [← map_sub]
        exact (T.le_opNorm _).trans
          (mul_le_mul ht (h.incoming i hi') (norm_nonneg _) (by positivity))
      have hr : ‖T (sgn r i • L i seed) -
          signsOf r (i::js) • model rev D J endValue seed (i::js)‖ ≤
          ((n : ℝ) + 1) * (K^(n+1) * ε) := by
        have hh := ordered_error hK hε hb hp h i hi' js hj' 0 (by simpa using hj) seed .initial hs
        rw [map_zsmul,model,show signsOf r (i::js) =
          sgn r i * signsOf r js by simp [signsOf],mul_smul,← smul_sub]
        rcases sign_unit r i hi' with he' | he' <;>
          simpa only [he',T,hj,neg_smul,one_smul,norm_neg] using hh
      rw [term_cons]
      exact (split_error (T (P i u)) (T (sgn r i • L i seed)) _).trans
        ((add_le_add he hr).trans_eq (by ring))
  · rw [wrong_order rev D J endValue xs seed hs,smul_zero,sub_zero]
    simp only [W,if_neg hs,norm_zero]
    positivity

#print axioms ordered_error
#print axioms ordered_sum
end Helmholtz.Instability.Patch.WFC1
