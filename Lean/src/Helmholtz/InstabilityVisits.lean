import Helmholtz.Signs

/-!
## Ordered visits in the odd variation, lines 2466–2484.

An index sequence contains one entry per physical visit, including repeats.
We enumerate it by run lengths and strictly increasing distinct indices.
No multiplicity, partition of the lists, or reverse-orientation cancellation
is taken as a hypothesis. Analytic propagation is separate from this result.
-/

namespace Helmholtz.Instability.Visits
open Helmholtz2D.Signs

private theorem map_unique {α β : Type} (xs : List α) (f : α → β)
    (hn : xs.Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun hx hy hne he => hne (hi _ hx _ hy he)) hn

private theorem flat_unique {α β : Type} (xs : List α) (f : α → List β)
    (hn : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ f x, z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnot, hxs⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x (by simp), ih hxs (fun y hy => hf y (by simp [hy])) ?_, ?_⟩
    · intro a ha b hb
      exact hi a (by simp [ha]) b (by simp [hb])
    · intro a ha b hb he
      subst b
      obtain ⟨y, hy, hay⟩ := List.mem_flatMap.mp hb
      have hxy := hi x (by simp) y (by simp [hy]) a ha hay
      subst y
      exact hnot hy

/-- All lists with at most n entries drawn from [0,M). -/
def candidates (M : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: (List.range M).flatMap (fun m => (candidates M n).map (m :: ·))

theorem mem_candidates (M n : Nat) (xs : List Nat) :
    xs ∈ candidates M n ↔ xs.length ≤ n ∧ ∀ x ∈ xs, x < M := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [candidates]
  | succ n ih =>
    cases xs with
    | nil => simp [candidates]
    | cons x xs =>
      simp [candidates, List.mem_flatMap, ih]
      grind

theorem nodup_candidates (M n : Nat) : (candidates M n).Nodup := by
  induction n with
  | zero => simp [candidates]
  | succ n ih =>
    rw [candidates, List.nodup_cons]
    refine ⟨by simp [List.mem_flatMap], flat_unique _ _ List.nodup_range ?_ ?_⟩
    · intro m _
      exact map_unique _ _ ih (fun _ _ _ _ h => (List.cons.inj h).2)
    · intro m _ k _ xs h₁ h₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨_, _, he⟩ := List.mem_map.mp h₂
      exact (List.cons.inj he).1.symm

def compositions (d : Nat) : List (List Nat) :=
  (candidates (d+1) d).filter (fun ms => ms.all (· > 0) && ms.sum == d)

theorem mem_compositions (d : Nat) (ms : List Nat) :
    ms ∈ compositions d ↔ (∀ m ∈ ms, 0 < m) ∧ ms.sum = d := by
  have aux : ∀ xs : List Nat, (∀ x ∈ xs, 0 < x) →
      xs.length ≤ xs.sum ∧ ∀ x ∈ xs, x ≤ xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      have hx := h x (by simp)
      obtain ⟨hl, hb⟩ := ih (fun y hy => h y (by simp [hy]))
      rw [List.length_cons, List.sum_cons]
      refine ⟨by omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · omega
      · have := hb y h
        omega
  simp only [compositions, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq, mem_candidates]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨hl, hb⟩ := aux ms h.1
  rw [← h.2]
  exact ⟨hl, fun x hx => Nat.lt_succ_of_le (hb x hx)⟩

theorem nodup_compositions (d : Nat) : (compositions d).Nodup :=
  (nodup_candidates _ _).sublist (List.filter_sublist)

/-- Expand one multiplicity pattern into a full sequence of visits. -/
def expand : List Nat → List Nat → List Nat
  | m::ms, j::js => List.replicate m j ++ expand ms js
  | _, _ => []

theorem expand_mem {ms js : List Nat} {j : Nat}
    (h : j ∈ expand ms js) : j ∈ js := by
  induction ms generalizing js with
  | nil => simp [expand] at h
  | cons m ms ih =>
    cases js with
    | nil => simp [expand] at h
    | cons k ks =>
      rw [expand, List.mem_append] at h
      exact List.mem_cons.mpr (h.imp (fun h' => (List.mem_replicate.mp h').2) (fun h' => ih h'))

theorem expand_length {ms js : List Nat} (h : js.length = ms.length) :
    (expand ms js).length = ms.sum := by
  induction ms generalizing js with
  | nil => simp [expand]
  | cons m ms ih =>
    cases js with
    | nil => simp at h
    | cons k ks => simp [expand, ih (js := ks) (by simpa using h)]

theorem expand_ordered (ms js : List Nat) (h : js.Pairwise (· < ·)) :
    (expand ms js).Pairwise (· ≤ ·) := by
  induction ms generalizing js with
  | nil => simp [expand]
  | cons m ms ih =>
    cases js with
    | nil => simp [expand]
    | cons k ks =>
      obtain ⟨hl, hp⟩ := List.pairwise_cons.mp h
      rw [expand, List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (.inr (Nat.le_refl _)), ih ks hp, ?_⟩
      intro a ha b hb
      rw [(List.mem_replicate.mp ha).2]
      exact Nat.le_of_lt (hl b (expand_mem hb))


/-- A run decomposition with explicit bounds. -/
structure Valid (M : Nat) (xs ms js : List Nat) : Prop where
  positive : ∀ m ∈ ms, 0 < m
  size : js.length = ms.length
  increasing : js.Pairwise (· < ·)
  bound : ∀ j ∈ js, j < M
  expands : expand ms js = xs

/-- Every nondecreasing sequence has a representation by positive lengths
and strictly increasing patch indices. -/
theorem runs_exist {M : Nat} (xs : List Nat) (ho : xs.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ xs, x < M) : ∃ ms js, Valid M xs ms js := by
  induction xs with
  | nil => exact ⟨[], [], by constructor <;> simp [expand]⟩
  | cons x xs ih =>
    obtain ⟨hlo, hxs⟩ := List.pairwise_cons.mp ho
    have hx := hb x (by simp)
    obtain ⟨ms, js, h⟩ := ih hxs (fun y hy => hb y (by simp [hy]))
    obtain ⟨hp, hl, hj, ht, he⟩ := h
    cases js with
    | nil =>
      cases ms with
      | nil =>
        change [] = xs at he
        subst xs
        exact ⟨[1], [x], by constructor <;> simp [hx, expand]⟩
      | cons => simp at hl
    | cons j js =>
      cases ms with
      | nil => simp at hl
      | cons m ms =>
        have hm := hp m (by simp)
        have hjx : x ≤ j := hlo j (by
          rw [← he, expand, List.mem_append]
          exact Or.inl (List.mem_replicate.mpr ⟨by omega, rfl⟩))
        by_cases h : x = j
        · subst j
          refine ⟨(m+1)::ms, x::js, ?_, hl, hj, ht, ?_⟩
          · intro i hi
            rcases List.mem_cons.mp hi with rfl | h'
            · omega
            · exact hp i (by simp [h'])
          · rw [← he, expand, expand, List.replicate_succ, List.cons_append]
        · refine ⟨1::m::ms, x::j::js, ?_, by simp only [List.length_cons, hl], ?_, ?_, ?_⟩
          · intro i hi
            rcases List.mem_cons.mp hi with rfl | h'
            · omega
            · exact hp i h'
          · refine List.pairwise_cons.mpr ⟨?_, hj⟩
            intro i hi
            rcases List.mem_cons.mp hi with rfl | h'
            · omega
            · have := (List.pairwise_cons.mp hj).1 i h'
              omega
          · intro i hi
            rcases List.mem_cons.mp hi with rfl | h'
            · exact hx
            · exact ht i h'
          · rw [expand, he]
            rfl

private theorem replicate_unique {x : Nat} {xs ys : List Nat}
    (hx : x ∉ xs) (hy : x ∉ ys) {m n : Nat}
    (he : List.replicate m x ++ xs = List.replicate n x ++ ys) :
    m = n ∧ xs = ys := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa using he
    | succ n =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at he
      exact False.elim (hx (by rw [he]; simp))
  | succ m ih =>
    cases n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at he
      exact False.elim (hy (by rw [← he]; simp))
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at he
      obtain ⟨h, ht⟩ := ih he.2
      exact ⟨congrArg Nat.succ h, ht⟩

/-- No sequence is counted by two distinct multiplicity patterns or by
two distinct choices of strictly increasing positions. -/
theorem runs_unique {M : Nat} {xs ms js ns ks : List Nat}
    (h₁ : Valid M xs ms js) (h₂ : Valid M xs ns ks) : ms = ns ∧ js = ks := by
  induction ms generalizing xs js ns ks with
  | nil =>
    have hj : js = [] := List.eq_nil_of_length_eq_zero h₁.size
    have hx : xs = [] := h₁.expands.symm
    have hsum := expand_length h₂.size
    rw [h₂.expands, hx, List.length_nil] at hsum
    cases ns with
    | nil =>
      have hk : ks = [] := List.eq_nil_of_length_eq_zero h₂.size
      exact ⟨rfl, hj.trans hk.symm⟩
    | cons n ns =>
      have hn := h₂.positive n (by simp)
      rw [List.sum_cons] at hsum
      omega
  | cons m ms ih =>
    obtain ⟨hp, hl, hj, ht, he⟩ := h₁
    obtain ⟨hp', hl', hj', ht', he'⟩ := h₂
    have hm := hp m (by simp)
    have hx := expand_length hl
    rw [he, List.sum_cons] at hx
    have hx' := expand_length hl'
    rw [he'] at hx'
    cases ns with
    | nil => simp only [List.sum_nil] at hx'; omega
    | cons n ns =>
      have hn := hp' n (by simp)
      cases js with
      | nil => simp at hl
      | cons j js =>
        cases ks with
        | nil => simp at hl'
        | cons k ks =>
          rw [expand] at he he'
          have hprefix := he.trans he'.symm
          have hjk : j = k := by
            cases m with
            | zero => omega
            | succ m =>
              cases n with
              | zero => omega
              | succ n =>
                rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append] at hprefix
                exact (List.cons.inj hprefix).1
          subst k
          obtain ⟨ha, hjt⟩ := List.pairwise_cons.mp hj
          obtain ⟨hb, hkt⟩ := List.pairwise_cons.mp hj'
          obtain ⟨hmn, htail⟩ := replicate_unique
            (fun h => Nat.lt_irrefl _ (ha j (expand_mem h)))
            (fun h => Nat.lt_irrefl _ (hb j (expand_mem h))) hprefix
          obtain ⟨hms, hjs⟩ := ih
            (show Valid M (expand ms js) ms js from
              ⟨fun i hi => hp i (by simp [hi]), by simpa using hl, hjt,
                fun i hi => ht i (by simp [hi]), rfl⟩)
            (show Valid M (expand ms js) ns ks from
              ⟨fun i hi => hp' i (by simp [hi]), by simpa using hl', hkt,
                fun i hi => ht' i (by simp [hi]), htail.symm⟩)
          rw [hmn, hms, hjs]
          exact ⟨rfl, rfl⟩

/-- Enumerate all ordered contributions exactly once. -/
def increasing (M d : Nat) : List (List Nat) :=
  (compositions d).flatMap (fun ms => (tuples 0 M ms.length).map (expand ms))

theorem valid_tuple {M d : Nat} {ms js : List Nat}
    (hm : ms ∈ compositions d) (hj : js ∈ tuples 0 M ms.length) :
    Valid M (expand ms js) ms js := by
  obtain ⟨hl, ho, hb⟩ := (mem_tuples _ _ _ _).mp hj
  exact ⟨((mem_compositions d ms).mp hm).1, hl, ho,
    fun i hi => by have := hb i hi; omega, rfl⟩

theorem mem_increasing (M d : Nat) (xs : List Nat) :
    xs ∈ increasing M d ↔ xs.length = d ∧ xs.Pairwise (· ≤ ·) ∧ ∀ i ∈ xs, i < M := by
  rw [increasing, List.mem_flatMap]
  constructor
  · rintro ⟨ms, hm, he⟩
    obtain ⟨js, hj, rfl⟩ := List.mem_map.mp he
    have hv := valid_tuple hm hj
    exact ⟨(expand_length hv.size).trans ((mem_compositions _ _).mp hm).2,
      expand_ordered _ _ hv.increasing, fun i hi => hv.bound i (expand_mem hi)⟩
  · rintro ⟨hl, ho, hb⟩
    obtain ⟨ms, js, hv⟩ := runs_exist xs ho hb
    refine ⟨ms, (mem_compositions _ _).mpr ⟨hv.positive, ?_⟩,
      List.mem_map.mpr ⟨js, (mem_tuples _ _ _ _).mpr ⟨hv.size, hv.increasing, ?_⟩, hv.expands⟩⟩
    · rw [← expand_length hv.size, hv.expands, hl]
    · intro j hj
      have := hv.bound j hj
      omega

theorem nodup_increasing (M d : Nat) : (increasing M d).Nodup := by
  apply flat_unique _ _ (nodup_compositions d)
  · intro ms hm
    apply map_unique _ _ (nodup_tuples _ _ _)
    intro js hj ks hk he
    have hv := valid_tuple hm hj
    rw [he] at hv
    exact (runs_unique hv (valid_tuple hm hk)).2
  · intro ms hm ns hn xs hx hy
    obtain ⟨js, hj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ks, hk, he⟩ := List.mem_map.mp hy
    have hv := valid_tuple hn hk
    rw [he] at hv
    exact (runs_unique (valid_tuple hm hj) hv).1

def decreasing (M d : Nat) : List (List Nat) := (increasing M d).map List.reverse

theorem mem_decreasing (M d : Nat) (xs : List Nat) :
    xs ∈ decreasing M d ↔ xs.length = d ∧ xs.Pairwise (· ≥ ·) ∧ ∀ i ∈ xs, i < M := by
  have he : xs ∈ decreasing M d ↔ xs.reverse ∈ increasing M d := by
    rw [decreasing, List.mem_map]
    constructor
    · rintro ⟨ys, hy, rfl⟩
      simpa
    · intro h
      exact ⟨_, h, List.reverse_reverse _⟩
  simp only [he, mem_increasing, List.length_reverse, List.pairwise_reverse, List.mem_reverse]

theorem nodup_decreasing (M d : Nat) : (decreasing M d).Nodup := by
  exact map_unique _ _ (nodup_increasing M d) (fun _ _ _ _ h => List.reverse_inj.mp h)

private theorem repeat_prod (σ : Nat → Int) (j m : Nat) :
    ((List.replicate m j).map σ).prod = σ j ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, Int.pow_succ']

theorem sign_product (σ : Nat → Int) {ms js : List Nat} (h : js.length = ms.length) :
    ((expand ms js).map σ).prod = monomial σ ms js := by
  induction ms generalizing js with
  | nil => cases js <;> simp_all [monomial, expand]
  | cons m ms ih =>
    cases js with
    | nil => simp at h
    | cons j js =>
      rw [expand, List.map_append, List.prod_append_int, repeat_prod, monomial,
        ih (js := js) (by simpa using h)]

def orient (reverse : Bool) (xs : List Nat) := if reverse then xs.reverse else xs

theorem sign_oriented (σ : Nat → Int) (reverse : Bool)
    {ms js : List Nat} (h : js.length = ms.length) :
    ((orient reverse (expand ms js)).map σ).prod = monomial σ ms js := by
  cases reverse
  · exact sign_product σ h
  · simp only [orient, if_true, List.map_reverse, List.prod_reverse_int, sign_product σ h]

theorem orient_expand (reverse : Bool) {ms js : List Nat} (h : js.length = ms.length) :
    orient reverse (expand ms js) = expand (orient reverse ms) (orient reverse js) := by
  cases reverse
  · rfl
  · change (expand ms js).reverse = expand ms.reverse js.reverse
    have snoc (as bs : List Nat) (hh : bs.length = as.length) (m j : Nat) :
        expand (as ++ [m]) (bs ++ [j]) = expand as bs ++ List.replicate m j := by
      induction as generalizing bs with
      | nil => cases bs <;> simp_all [expand]
      | cons a as ih =>
        cases bs with
        | nil => simp at hh
        | cons b bs =>
          simp only [List.cons_append, expand, List.append_assoc, ih bs (by simpa using hh)]
    induction ms generalizing js with
    | nil => cases js <;> simp_all [expand]
    | cons m ms ih =>
      cases js with
      | nil => simp at h
      | cons j js =>
        have hh : js.length = ms.length := by simpa using h
        rw [expand, List.reverse_append, List.reverse_replicate, ih hh, List.reverse_cons,
          List.reverse_cons, snoc _ _ (by simpa using hh)]


def visits (M d : Nat) (rev : Bool) := if rev then decreasing M d else increasing M d

theorem nodup_visits (M d : Nat) (rev : Bool) : (visits M d rev).Nodup := by
  cases rev
  · exact nodup_increasing M d
  · exact nodup_decreasing M d

theorem mem_visits (M d : Nat) (rev : Bool) (xs : List Nat) :
    xs ∈ visits M d rev ↔ xs.length = d ∧
      xs.Pairwise (fun i j => if rev then i ≥ j else i ≤ j) ∧ ∀ i ∈ xs, i < M := by
  cases rev
  · exact mem_increasing M d xs
  · exact mem_decreasing M d xs

private theorem visit_sum {E : Type _} [Zero E] [Add E]
    (hzero : ∀ x : E, 0 + x = x)
    (hassoc : ∀ x y z : E, x + y + z = x + (y + z))
    (as bs : List E) : (as ++ bs).sum = as.sum + bs.sum := by
  induction as with
  | nil => simp [hzero]
  | cons a as ih => rw [List.cons_append, List.sum_cons, ih, List.sum_cons, hassoc]

/-- For either direction, a leading term depending on the actual
consecutive multiplicities through an arbitrary additive function of
the sign product contributes zero. The errors may depend on every
individual visit. This uses only the additive laws indicated, so it
applies to operator-valued terms as well as scalars. -/
theorem cancel_visits {E : Type _} [Zero E] [Add E]
    (hzero : ∀ x : E, 0 + x = x)
    (hassoc : ∀ x y z : E, x + y + z = x + (y + z))
    (hcomm : ∀ x y : E, x + y = y + x)
    (r d : Nat) (odd : d % 2 = 1) (bound : d < 2*r) (rev : Bool)
    (term err : List Nat → E) (lead : List Nat → Int → E)
    (h0 : ∀ ms, lead ms 0 = 0)
    (hadd : ∀ ms u v, lead ms (u + v) = lead ms u + lead ms v)
    (hterm : ∀ xs ms js, Valid (2^r) xs ms js → xs.length = d →
      term (orient rev xs) = lead (orient rev ms)
        (((orient rev xs).map (fun j => (word r)[j]?.getD 0)).prod) + err (orient rev xs)) :
    ((visits (2^r) d rev).map term).sum = ((visits (2^r) d rev).map err).sum := by
  let σ := fun j : Nat => (word r)[j]?.getD 0
  let full := fun ms js => orient rev (expand ms js)
  let group := fun ms : List Nat => (tuples 0 (2^r) ms.length).map (full ms)
  have split : ∀ ms ∈ compositions d, ∀ ts : List (List Nat),
      (∀ js ∈ ts, js ∈ tuples 0 (2^r) ms.length) →
      ((ts.map (full ms)).map term).sum =
      lead (orient rev ms) (ts.map (monomial σ ms)).sum + ((ts.map (full ms)).map err).sum := by
    intro ms hm ts
    induction ts with
    | nil => simp [h0, hzero]
    | cons js ts ih =>
      intro ht
      have hv := valid_tuple hm (ht js (by simp))
      have hl := (expand_length hv.size).trans ((mem_compositions d ms).mp hm).2
      have hs := hterm _ _ _ hv hl
      rw [sign_oriented _ rev hv.size] at hs
      have he : term (full ms js) =
          lead (orient rev ms) (monomial σ ms js) + err (full ms js) := hs
      simp only [List.map_cons, List.sum_cons, he, ih (fun j hj => ht j (by simp [hj])), hadd]
      rw [hassoc, hassoc, ← hassoc (err (full ms js)), hcomm (err (full ms js)), hassoc]
  have vanish : ∀ ms ∈ compositions d, ((group ms).map term).sum = ((group ms).map err).sum := by
    intro ms hm
    obtain ⟨hp, hd⟩ := (mem_compositions d ms).mp hm
    have hz := signs r ms hp (by omega) (by omega)
    unfold orderedSum at hz
    unfold group
    rw [split ms hm _ (fun _ h => h), hz, h0, hzero]
  have partition : visits (2^r) d rev = (compositions d).flatMap group := by
    cases rev
    · rfl
    · simp only [visits, decreasing, increasing, List.map_flatMap, List.map_map,
        Function.comp_def, group, full, orient, if_true]
  rw [partition]
  have finish : ∀ ps : List (List Nat), (∀ ms ∈ ps, ms ∈ compositions d) →
      ((ps.flatMap group).map term).sum = ((ps.flatMap group).map err).sum := by
    intro ps
    induction ps with
    | nil => simp
    | cons ms ps ih =>
      intro hp
      rw [List.flatMap_cons, List.map_append, List.map_append,
        visit_sum hzero hassoc, visit_sum hzero hassoc, vanish ms (hp ms (by simp)),
        ih (fun i hi => hp i (by simp [hi]))]
  exact finish _ (fun _ h => h)


/-- The full list before the propagation test, with no monotonicity condition. -/
def allVisits (M : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => (List.range M).flatMap (fun j => (allVisits M d).map (j :: ·))

theorem mem_allVisits (M d : Nat) (xs : List Nat) :
    xs ∈ allVisits M d ↔ xs.length = d ∧ ∀ i ∈ xs, i < M := by
  induction d generalizing xs with
  | zero => cases xs <;> simp [allVisits]
  | succ d ih =>
    cases xs with
    | nil => simp [allVisits]
    | cons x xs =>
      simp [allVisits, List.mem_flatMap, ih]
      grind

theorem nodup_allVisits (M d : Nat) : (allVisits M d).Nodup := by
  induction d with
  | zero => simp [allVisits]
  | succ d ih =>
    rw [allVisits]
    apply flat_unique _ _ List.nodup_range
    · intro _ _
      exact map_unique _ _ ih (fun _ _ _ _ h => (List.cons.inj h).2)
    · intro _ _ _ _ _ h₁ h₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨_, _, he⟩ := List.mem_map.mp h₂
      exact (List.cons.inj he).1.symm

theorem count_allVisits (M d : Nat) : (allVisits M d).length = M^d := by
  induction d with
  | zero => simp [allVisits]
  | succ d ih =>
    have h (js : List Nat) :
        (js.flatMap (fun j => (allVisits M d).map (j :: ·))).length = js.length * M^d := by
      induction js with
      | nil => simp
      | cons j js hj =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, hj,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [allVisits, h, List.length_range, Nat.pow_succ, Nat.mul_comm]

/-- Paths contrary to the chosen direction. Their contribution is a
remainder term by propagation, not by combinatorial cancellation. -/
def contrary (M d : Nat) (rev : Bool) :=
  (allVisits M d).filter (fun xs => decide (xs ∉ visits M d rev))

theorem partition_visits (M d : Nat) (rev : Bool) :
    (allVisits M d).Perm (visits M d rev ++ contrary M d rev) := by
  have hmem (xs : List Nat) : xs ∈ contrary M d rev ↔
      xs ∈ allVisits M d ∧ xs ∉ visits M d rev := by simp [contrary]
  have hind (xs : List Nat) (h : xs ∈ visits M d rev) : xs ∈ allVisits M d := by
    obtain ⟨hl, _, hb⟩ := (mem_visits _ _ _ _).mp h
    exact (mem_allVisits _ _ _).mpr ⟨hl, hb⟩
  have hn : (visits M d rev ++ contrary M d rev).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_visits _ _ _,
      (nodup_allVisits _ _).sublist List.filter_sublist, ?_⟩
    intro x hx y hy he
    subst y
    exact ((hmem _).mp hy).2 hx
  apply List.perm_iff_count.mpr
  intro xs
  rw [(nodup_allVisits M d).count, hn.count]
  simp only [List.mem_append, hmem]
  by_cases h : xs ∈ visits M d rev
  · simp [h, hind xs h]
  · simp [h]

private theorem sum_permutation {E : Type _} [Zero E] [Add E]
    (hassoc : ∀ x y z : E, x + y + z = x + (y + z))
    (hcomm : ∀ x y : E, x + y = y + x) {xs ys : List E}
    (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap a b xs =>
    simp only [List.sum_cons]
    rw [← hassoc, hcomm b a, hassoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- End of the discrete part of Lemma 6.2. The sum is over all M^d
sequences before imposing propagation. For each monotone sequence only
its entrywise expansion is required. The hypotheses on nonmonotone
sequences say that the entire contribution is an error. -/
theorem cancel_all_visits {E : Type _} [Zero E] [Add E]
    (hzero : ∀ x : E, 0 + x = x)
    (hassoc : ∀ x y z : E, x + y + z = x + (y + z))
    (hcomm : ∀ x y : E, x + y = y + x)
    (r d : Nat) (odd : d % 2 = 1) (bound : d < 2*r) (rev : Bool)
    (term err : List Nat → E) (lead : List Nat → Int → E)
    (h0 : ∀ ms, lead ms 0 = 0)
    (hadd : ∀ ms u v, lead ms (u + v) = lead ms u + lead ms v)
    (hterm : ∀ xs ms js, Valid (2^r) xs ms js → xs.length = d →
      term (orient rev xs) = lead (orient rev ms)
        (((orient rev xs).map (fun j => (word r)[j]?.getD 0)).prod) + err (orient rev xs))
    (hwrong : ∀ xs, xs.length = d → (∀ i ∈ xs, i < 2^r) →
      ¬xs.Pairwise (fun i j => if rev then i ≥ j else i ≤ j) → term xs = err xs) :
    ((allVisits (2^r) d).map term).sum = ((allVisits (2^r) d).map err).sum := by
  have hc := cancel_visits hzero hassoc hcomm r d odd bound rev term err lead h0 hadd hterm
  have hw : ((contrary (2^r) d rev).map term) = ((contrary (2^r) d rev).map err) := by
    apply List.map_congr_left
    intro xs hx
    simp only [contrary, List.mem_filter, decide_eq_true_eq, mem_allVisits, mem_visits] at hx
    exact hwrong xs hx.1.1 hx.1.2 (fun h => hx.2 ⟨hx.1.1, h, hx.1.2⟩)
  have hp := partition_visits (2^r) d rev
  rw [sum_permutation hassoc hcomm (hp.map term), sum_permutation hassoc hcomm (hp.map err),
    List.map_append, List.map_append, visit_sum hzero hassoc, visit_sum hzero hassoc, hc, hw]

#print axioms mem_allVisits
#print axioms nodup_allVisits
#print axioms count_allVisits
#print axioms partition_visits
#print axioms cancel_all_visits


section Resolvent
open Lean.Grind
open Lean.Grind.Semiring

variable {A : Type _} [Ring A]

/-- The last encountered multiplier acts beside the measurement T.
Earlier multipliers act in reverse multiplication order on the input.
The empty word has no use in a positive-order variation. -/
def interaction (T R : A) (Q : Nat → A) : List Nat → A
  | [] => 0
  | [j] => T * Q j
  | j::k::js => interaction T R Q (k::js) * (R * Q j)

def patchSum (M : Nat) (Q : Nat → A) := ((List.range M).map Q).sum

private theorem sum_right {α : Type} (xs : List α) (f : α → A) (a : A) :
    (xs.map (fun x => f x * a)).sum = (xs.map f).sum * a := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul]
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, right_distrib]

private theorem sum_left {α : Type} (xs : List α) (f : α → A) (a : A) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, left_distrib]

private theorem appended_interaction (T R : A) (Q : Nat → A) (i : Nat) (xs : List Nat) :
    interaction T R Q (i::xs) =
      if xs = [] then T * Q i else interaction T R Q xs * (R * Q i) := by
  cases xs <;> simp [interaction]

private theorem interaction_step (T R : A) (Q : Nat → A) (M n : Nat) (js : List Nat) :
    ((js.flatMap (fun i => (allVisits M (n+1)).map (i :: ·))).map (interaction T R Q)).sum =
      ((allVisits M (n+1)).map (interaction T R Q)).sum * (R * (js.map Q).sum) := by
  induction js with
  | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil, mul_zero]
  | cons j js ih =>
    have h : (((allVisits M (n+1)).map (j :: ·)).map (interaction T R Q)).sum =
        ((allVisits M (n+1)).map (interaction T R Q)).sum * (R * Q j) := by
      rw [List.map_map, ← sum_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro xs hx
      have hl := ((mem_allVisits _ _ _).mp hx).1
      have hn : xs ≠ [] := by intro he; subst xs; simp at hl
      exact (appended_interaction T R Q j xs).trans (if_neg hn)
    rw [List.flatMap_cons, List.map_append, visit_sum AddCommMonoid.zero_add add_assoc,
      h, ih, List.map_cons, List.sum_cons, left_distrib, left_distrib]

/-- Lines 2305–2311 and 2466–2476. Exact noncommutative expansion of the
Born coefficient into all M^(n+1) individual visits. No propagation
estimate or commutation between the Green operator and the patches. -/
theorem born_visits (T R U : A) (Q : Nat → A) (M n : Nat) :
    T * patchSum M Q * ((R * patchSum M Q)^n * U) =
      ((allVisits M (n+1)).map (fun xs => interaction T R Q xs * U)).sum := by
  have h : ((allVisits M (n+1)).map (interaction T R Q)).sum =
      T * patchSum M Q * (R * patchSum M Q)^n := by
    induction n with
    | zero =>
      have hs (js : List Nat) :
          ((js.flatMap (fun i => (allVisits M 0).map (i :: ·))).map (interaction T R Q)).sum =
          T * (js.map Q).sum := by
        induction js with
        | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil, mul_zero]
        | cons j js ih =>
          rw [List.flatMap_cons, List.map_append, visit_sum AddCommMonoid.zero_add add_assoc, ih,
            List.map_cons, List.sum_cons, left_distrib]
          simp [allVisits, interaction, add_zero]
      rw [allVisits, hs, pow_zero, mul_one]
      rfl
    | succ n ih =>
      rw [allVisits, interaction_step, ih, pow_succ, mul_assoc (T * patchSum M Q)]
      rfl
  rw [sum_right, h, mul_assoc (T * patchSum M Q)]

/-- Lines 2472–2484. Applying the discrete cancellation to the original
operator product. Q is the family of signed patch multipliers. Only
per-path propagation and the sign dependence of the leading field are
hypotheses. The equality of the original operator and the sum over
paths, the combinatorics, and cancellation are all proved above. -/
theorem born_cancellation (T R U : A) (Q : Nat → A) (r n : Nat)
    (odd : (n+1) % 2 = 1) (bound : n+1 < 2*r) (rev : Bool)
    (err : List Nat → A) (lead : List Nat → Int → A)
    (h0 : ∀ ms, lead ms 0 = 0)
    (hadd : ∀ ms u v, lead ms (u + v) = lead ms u + lead ms v)
    (hterm : ∀ xs ms js, Valid (2^r) xs ms js → xs.length = n+1 →
      interaction T R Q (orient rev xs) * U = lead (orient rev ms)
        (((orient rev xs).map (fun j => (word r)[j]?.getD 0)).prod) + err (orient rev xs))
    (hwrong : ∀ xs : List Nat, xs.length = n+1 → (∀ i ∈ xs, i < 2^r) →
      ¬xs.Pairwise (fun i j => if rev then i ≥ j else i ≤ j) → interaction T R Q xs * U = err xs) :
    T * patchSum (2^r) Q * ((R * patchSum (2^r) Q)^n * U) =
      ((allVisits (2^r) (n+1)).map err).sum := by
  rw [born_visits]
  exact cancel_all_visits AddCommMonoid.zero_add add_assoc add_comm r (n+1) odd bound rev
    (fun xs => interaction T R Q xs * U) err lead h0 hadd hterm hwrong

#print axioms born_visits
#print axioms born_cancellation
end Resolvent

#print axioms mem_candidates
#print axioms nodup_candidates
#print axioms mem_compositions
#print axioms nodup_compositions
#print axioms expand_mem
#print axioms expand_length
#print axioms expand_ordered
#print axioms runs_exist
#print axioms runs_unique
#print axioms valid_tuple
#print axioms mem_increasing
#print axioms nodup_increasing
#print axioms mem_decreasing
#print axioms nodup_decreasing
#print axioms sign_product
#print axioms sign_oriented
#print axioms orient_expand
#print axioms nodup_visits
#print axioms mem_visits
#print axioms cancel_visits

end Helmholtz.Instability.Visits

