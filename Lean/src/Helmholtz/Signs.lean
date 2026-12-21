import Std

/-!
# Cancellation of the odd ordered sign sums

Source: lines 2181, 2240, 2256–2279 of source/main.tex. Independent of Mathlib.
A list of positive naturals represents the multiplicities, in their specified order.
The proof uses cuts of this list in place of noncommuting formal power series.
The final theorem is about sums over strictly increasing tuples, with no repetitions.
-/

namespace Helmholtz2D.Signs

def word : Nat → List Int
  | 0 => [1]
  | r+1 => word r ++ (word r).map (fun x => -x)

theorem word_length (r : Nat) : (word r).length = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [word, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Skip or use the first position. In particular an empty selection has weight one. -/
def coeff : List Int → List Nat → Int
  | _, [] => 1
  | [], _::_ => 0
  | x::xs, m::ms => coeff xs (m::ms) + x^m * coeff xs ms

private theorem flip_coeff (xs : List Int) (ms : List Nat) :
    coeff (xs.map (fun x => -x)) ms = (-1 : Int)^ms.sum * coeff xs ms := by
  induction xs generalizing ms with
  | nil => cases ms <;> simp [coeff]
  | cons x xs ih =>
    cases ms with
    | nil => simp [coeff]
    | cons m ms =>
      have neg : (-x)^m = (-1 : Int)^m * x^m := by
        rw [Int.neg_eq_neg_one_mul x, Int.mul_pow]
      simp only [List.map_cons, coeff, ih, List.sum_cons, Int.pow_add, neg]
      rw [Int.mul_add]
      congr 1
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (x^m) ((-1 : Int)^ms.sum)]

/-- Sum over cuts with prefix p already committed to the first word. -/
private def cuts (xs ys : List Int) (p : List Nat) : List Nat → Int
  | [] => coeff xs p
  | m::ms => coeff xs p * coeff ys (m::ms) + cuts xs ys (p ++ [m]) ms

private theorem cuts_cons (x : Int) (xs ys : List Int) (j : Nat)
    (p ms : List Nat) :
    cuts (x::xs) ys (j::p) ms = cuts xs ys (j::p) ms + x^j * cuts xs ys p ms := by
  induction ms generalizing p with
  | nil => simp only [cuts, coeff]
  | cons m ms ih =>
    simp only [cuts, List.cons_append, coeff, ih, Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega

private theorem cuts_nil (ys : List Int) (j : Nat) (p ms : List Nat) :
    cuts [] ys (j::p) ms = 0 := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih => simp [cuts, coeff, ih]

private theorem append_coeff (xs ys : List Int) (ms : List Nat) :
    coeff (xs ++ ys) ms = cuts xs ys [] ms := by
  induction xs generalizing ms with
  | nil => cases ms <;> simp [cuts, coeff, cuts_nil]
  | cons x xs ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      rw [List.cons_append, coeff, ih (m::ms), ih ms]
      simp only [cuts, coeff, List.nil_append, cuts_cons, Int.one_mul, Int.add_assoc]

private def Pos (ms : List Nat) : Prop := ∀ m ∈ ms, 0 < m

private theorem weight_pos (p : List Nat) (hp : Pos p) (hne : p ≠ []) :
    0 < p.sum := by
  cases p with
  | nil => contradiction
  | cons m ms =>
    have hm := hp m (by simp)
    rw [List.sum_cons]
    omega

/-- Dropping a nonempty even-weight part decreases the weight by at least two. -/
private theorem internal_zero (r : Nat)
    (ih : ∀ ms, Pos ms → ms.sum % 2 = 1 → ms.sum < 2*r → coeff (word r) ms = 0)
    (p q : List Nat) (hp : p ≠ []) (hq : q ≠ [])
    (pos : Pos (p ++ q)) (odd : (p ++ q).sum % 2 = 1)
    (bound : (p ++ q).sum < 2*(r+1)) :
    coeff (word r) p * coeff ((word r).map (fun x => -x)) q = 0 := by
  have pp : Pos p := fun m hm => pos m (List.mem_append.mpr (.inl hm))
  have pq : Pos q := fun m hm => pos m (List.mem_append.mpr (.inr hm))
  have hp' := weight_pos p pp hp
  have hq' := weight_pos q pq hq
  rw [List.sum_append_nat] at odd bound
  by_cases h : p.sum % 2 = 1
  · rw [ih p pp h (by omega), Int.zero_mul]
  · rw [flip_coeff, ih q pq (by omega) (by omega), Int.mul_zero, Int.mul_zero]

private theorem last_cut (r : Nat)
    (ih : ∀ ms, Pos ms → ms.sum % 2 = 1 → ms.sum < 2*r → coeff (word r) ms = 0)
    (p q : List Nat) (hp : p ≠ [])
    (pos : Pos (p ++ q)) (odd : (p ++ q).sum % 2 = 1)
    (bound : (p ++ q).sum < 2*(r+1)) :
    cuts (word r) ((word r).map (fun x => -x)) p q = coeff (word r) (p ++ q) := by
  induction q generalizing p with
  | nil => simp [cuts]
  | cons m ms step =>
    rw [cuts, internal_zero r ih p (m::ms) hp (by simp) pos odd bound, Int.zero_add]
    have h := step (p ++ [m]) (by simp)
      (by simpa only [List.append_assoc, List.singleton_append] using pos)
      (by simpa only [List.append_assoc, List.singleton_append] using odd)
      (by simpa only [List.append_assoc, List.singleton_append] using bound)
    simpa only [List.append_assoc, List.singleton_append] using h

private theorem cancel (r : Nat) :
    ∀ ms, Pos ms → ms.sum % 2 = 1 → ms.sum < 2*r → coeff (word r) ms = 0 := by
  induction r with
  | zero => intro ms _ _ bound; omega
  | succ r ih =>
    intro ms pos odd bound
    cases ms with
    | nil => simp at odd
    | cons m ms =>
      have parity : (-1 : Int)^(m::ms).sum = -1 := by
        have h := Int.neg_pow (m := 1) (n := (m::ms).sum)
        rw [odd, Int.one_pow, Int.mul_one, Int.pow_one] at h
        exact h
      rw [word, append_coeff, cuts, coeff, Int.one_mul, flip_coeff, parity,
        Int.neg_one_mul, List.nil_append, last_cut r ih [m] ms (by simp) pos odd bound]
      rw [List.singleton_append]
      omega

/-- Candidate index tuples for the half-open interval [lo,lo+n). -/
def tuples (lo : Nat) : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _+1 => []
  | n+1, s+1 =>
    tuples (lo+1) n (s+1) ++ (tuples (lo+1) n s).map (fun js => lo::js)

/-- Membership means precisely the three constraints on an ordered choice. -/
theorem mem_tuples (lo n s : Nat) (js : List Nat) :
    js ∈ tuples lo n s ↔ js.length = s ∧ js.Pairwise (· < ·) ∧
      ∀ j ∈ js, lo ≤ j ∧ j < lo+n := by
  induction n generalizing lo s js with
  | zero =>
    cases s <;> cases js <;> simp [tuples] <;> omega
  | succ n ih =>
    cases s with
    | zero => cases js <;> simp [tuples]
    | succ s =>
      cases js with
      | nil => simp [tuples, ih]
      | cons j js =>
        rw [tuples, List.mem_append, ih, List.mem_map]
        constructor
        · rintro (⟨hl, hp, hb⟩ | ⟨t, ht, e⟩)
          · refine ⟨hl, hp, ?_⟩
            intro i hi
            have := hb i hi
            omega
          · cases e
            obtain ⟨hl, hp, hb⟩ := (ih _ _ _).mp ht
            refine ⟨by simp [hl], List.pairwise_cons.mpr ⟨?_,hp⟩, ?_⟩
            · intro i hi
              have := hb i hi
              omega
            · intro i hi
              rcases List.mem_cons.mp hi with h | h
              · omega
              · have := hb i h
                omega
        · rintro ⟨hl,hp,hb⟩
          have hj := hb j (by simp)
          have hp' := List.pairwise_cons.mp hp
          by_cases hj' : j = lo
          · subst j
            refine Or.inr ⟨js, (ih _ _ _).mpr ⟨?_,hp'.2,?_⟩,rfl⟩
            · simpa using hl
            · intro i hi
              have h₁ := hb i (by simp [hi])
              have h₂ := hp'.1 i hi
              omega
          · refine Or.inl ⟨hl,hp,?_⟩
            intro i hi
            have hi' := hb i hi
            rcases List.mem_cons.mp hi with h | h
            · omega
            · have := hp'.1 i h
              omega

theorem nodup_tuples (lo n s : Nat) : (tuples lo n s).Nodup := by
  induction n generalizing lo s with
  | zero => cases s <;> simp [tuples]
  | succ n ih =>
    cases s with
    | zero => simp [tuples]
    | succ s =>
      rw [tuples, List.nodup_append]
      refine ⟨ih _ _, ?_, ?_⟩
      · unfold List.Nodup
        rw [List.pairwise_map]
        simpa [List.Nodup] using ih (lo+1) s
      · intro a ha b hb eq
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
        have h := (mem_tuples _ _ _ _).mp ha
        have := h.2.2 lo (by rw [eq]; simp)
        omega

/-- Product of the powers of the entries. Mismatched lengths give zero. -/
def monomial (σ : Nat → Int) : List Nat → List Nat → Int
  | [], [] => 1
  | m::ms, j::js => σ j ^ m * monomial σ ms js
  | _, _ => 0

def orderedSum (σ : Nat → Int) (lo n : Nat) (ms : List Nat) : Int :=
  ((tuples lo n ms.length).map (monomial σ ms)).sum

private theorem sum_mul_left (xs : List (List Nat)) (a : Int) (f : List Nat → Int) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem sum_step (σ : Nat → Int) (lo n m : Nat) (ms : List Nat) :
    orderedSum σ lo (n+1) (m::ms) =
      orderedSum σ (lo+1) n (m::ms) + σ lo ^ m * orderedSum σ (lo+1) n ms := by
  unfold orderedSum
  simp only [List.length_cons, tuples, List.map_append, List.sum_append_int,
    List.map_map, Function.comp_def, monomial, sum_mul_left]

theorem ordered_eq_coeff (xs : List Int) (σ : Nat → Int) (lo : Nat) (ms : List Nat)
    (h : ∀ i, i < xs.length → σ (lo+i) = xs[i]?.getD 0) :
    orderedSum σ lo xs.length ms = coeff xs ms := by
  induction xs generalizing lo ms with
  | nil => cases ms <;> simp [orderedSum, tuples, monomial, coeff]
  | cons x xs ih =>
    have hx : σ lo = x := by simpa using h 0 (by simp)
    have ht : ∀ i, i < xs.length → σ (lo+1+i) = xs[i]?.getD 0 := by
      intro i hi
      rw [show lo+1+i = lo+(i+1) by omega]
      simpa only [List.getElem?_cons_succ] using h (i+1) (by simpa using hi)
    cases ms with
    | nil => simp [orderedSum, tuples, monomial, coeff]
    | cons m ms =>
      rw [List.length_cons, sum_step, coeff, hx, ih (lo+1) (m::ms) ht, ih (lo+1) ms ht]

/-- Lemma 6.1. The stronger bound includes all recursion depths, hence r ≥ 4. -/
theorem signs (r : Nat) (ms : List Nat) (positive : ∀ m ∈ ms, 0 < m)
    (odd : ms.sum % 2 = 1) (bound : ms.sum < 2*r) :
    orderedSum (fun j => (word r)[j]?.getD 0) 0 (2^r) ms = 0 := by
  rw [← word_length r, ordered_eq_coeff (word r) _ 0 ms (by intro i _; simp)]
  exact cancel r ms positive odd bound

#print axioms word_length
#print axioms mem_tuples
#print axioms nodup_tuples
#print axioms ordered_eq_coeff
#print axioms signs

end Helmholtz2D.Signs
