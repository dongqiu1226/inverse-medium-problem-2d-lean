import Helmholtz.OriginalInstability
import Helmholtz.Instability

/-!
# Source formula, finite Born remainder and the full labelled expansion

Class C. Manuscript cfca6635, lines 2281–2312 and 2466–2484.
The intended V consists of local Hilbert–Schmidt fields, H of angular
Hilbert–Schmidt operators, and A of bounded angular operators, all over
the underlying real scalars. G is the local outgoing inverse, M is
multiplication by n₀−1, I is the incident field, and Q is multiplication
by the signed perturbation. The free radiation map Y includes the fixed
normalization converting a volume source to S−Sfree.

We start from the undifferentiated free source representation and the
resolvent identity. No multiple-scattering coefficient, differentiated
measurement formula or bound for a sum of paths is a premise.
Constructing the operators for the actual scattering problem and proving
directional propagation remain open.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace Helmholtz.Instability.FirstBorn
open Original Helmholtz2D.Signs

variable {V H A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {U : Set ℝ}

abbrev Op (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

/-- The background exit map includes one return through M G₀. -/
def exitMap (Y : V →L[ℝ] H) (M G₀ : Op V) : V →L[ℝ] H :=
  Y.comp (ContinuousLinearMap.id ℝ V + M.comp G₀)

/-- Lines 2286–2312. Recover a fixed test map from volume sources.
In particular the multiplier M acts on the left of the outgoing inverse. -/
theorem source_difference (G : ℝ → Op V) (Q M : Op V) (I : V)
    (Y : V →L[ℝ] H) (ι : H →L[ℝ] A) (S : ℝ → A) (Sfree : A)
    (h₀ : (0 : ℝ) ∈ U)
    (hG : ∀ t ∈ U, ∀ u ∈ U, ∀ x, G u x - G t x = (u-t) • G t (Q (G u x)))
    (src : ∀ t ∈ U, S t = Sfree + (ι.comp Y) ((M + t • Q) (total G Q M I t))) :
    ∀ t ∈ U, S t = S 0 +
      t • ((ι.comp (exitMap Y M (G 0))).comp Q) (total G Q M I t) := by
  intro t ht
  let v := total G Q M I
  have hv : v t - v 0 = t • G 0 (Q (v t)) := by
    have h := (field_identities G Q M I hG).2 0 h₀ t ht
    rw [sub_zero] at h
    exact h
  have hm := congrArg M hv
  rw [map_sub, map_smul] at hm
  have he : (M + t • Q) (v t) = M (v 0) + t • (Q (v t) + M (G 0 (Q (v t)))) := by
    change M (v t) + t • Q (v t) = _
    rw [smul_add, ← hm]
    abel
  change S t = S 0 + t • ((ι.comp (exitMap Y M (G 0))).comp Q) (v t)
  rw [src t ht, src 0 h₀, zero_smul, add_zero]
  change Sfree + (ι.comp Y) ((M + t • Q) (v t)) =
    Sfree + (ι.comp Y) (M (v 0)) + _
  rw [he, map_add, map_smul, add_assoc] <;> rfl

/-- Horner form of the first d field terms, including the term of order zero. -/
def partialField (T : Op V) (x : V) (t : ℝ) : ℕ → V
  | 0 => 0
  | d+1 => x + t • T (partialField T x t d)

/-- The exact finite remainder holds even outside the Neumann disk. -/
theorem field_remainder (T : Op V) (x v : V) (t : ℝ)
    (step : v - x = t • T v) (d : ℕ) :
    v - partialField T x t d = (t^d) • ((T^d) v) := by
  induction d with
  | zero => simp [partialField]
  | succ d ih =>
    calc
      v - partialField T x t (d+1) =
          (v-x) - t • T (partialField T x t d) := by rw [partialField]; abel
      _ = t • T (v - partialField T x t d) := by rw [step, map_sub, smul_sub]
      _ = (t^(d+1)) • ((T^(d+1)) v) := by
        rw [ih, map_smul, smul_smul, pow_succ', pow_succ' T] <;> rfl

/-- Lines 2286–2312. No inverse norm of a Hilbert–Schmidt inclusion is used. -/
theorem source_remainder (G : ℝ → Op V) (Q M : Op V) (I : V)
    (Y : V →L[ℝ] H) (ι : H →L[ℝ] A) (S : ℝ → A) (Sfree : A)
    (h₀ : (0 : ℝ) ∈ U)
    (hG : ∀ t ∈ U, ∀ u ∈ U, ∀ x, G u x - G t x = (u-t) • G t (Q (G u x)))
    (src : ∀ t ∈ U, S t = Sfree + (ι.comp Y) ((M + t • Q) (total G Q M I t)))
    (t : ℝ) (ht : t ∈ U) (d : ℕ) :
    let T := (G 0).comp Q
    let L := (exitMap Y M (G 0)).comp Q
    let v := total G Q M I
    S t - (S 0 + ι (t • L (partialField T (v 0) t d))) =
      ι ((t^(d+1)) • L ((T^d) (v t))) := by
  let T := (G 0).comp Q
  let L := (exitMap Y M (G 0)).comp Q
  let v := total G Q M I
  have hv : v t - v 0 = t • T (v t) := by
    simpa only [sub_zero] using! (field_identities G Q M I hG).2 0 h₀ t ht
  have hs : S t = S 0 + ι (t • L (v t)) := by
    rw [map_smul]
    exact source_difference G Q M I Y ι S Sfree h₀ hG src t ht
  change S t - (S 0 + ι (t • L (partialField T (v 0) t d))) =
    ι ((t^(d+1)) • L ((T^d) (v t)))
  rw [hs, add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, ← map_sub,
    field_remainder T (v 0) (v t) t hv d, map_smul L, smul_smul, pow_succ']

/-- A bound for the actual remainder in H before applying the inclusion ι. -/
theorem tail_bound (T : Op V) (L : V →L[ℝ] H) (v : V) (t : ℝ) (d : ℕ) :
    ‖(t^(d+1)) • L ((T^d) v)‖ ≤
      (|t| * ‖L‖ * ‖v‖) * (|t| * ‖T‖)^d := by
  have hp : ‖(T^d) v‖ ≤ ‖T‖^d * ‖v‖ := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ' T, pow_succ' ‖T‖, mul_assoc]
      exact (T.le_opNorm ((T^d) v)).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  refine (mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) (by positivity)).trans_eq ?_
  rw [mul_pow, pow_succ]
  ring

/-- Convergence inside the Neumann disk. No such restriction is used
to identify the coefficients at t=0 or for the exact finite remainder. -/
theorem tail_tendsto (T : Op V) (L : V →L[ℝ] H) (v : V) (t : ℝ)
    (ht : |t| * ‖T‖ < 1) :
    Tendsto (fun d : ℕ => ‖(t^(d+1)) • L ((T^d) v)‖) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ |t| * ‖T‖) ht
  refine squeeze_zero (fun _ => norm_nonneg _) (tail_bound T L v t) ?_
  simpa only [mul_zero] using h.const_mul (|t| * ‖L‖ * ‖v‖)

/-! ## Enumerating actual noncommuting paths, lines 2305–2312 and 2466–2484 -/

/-- The first letter of a path acts nearest the detector. -/
def extendPaths (tails : List (List ℕ)) : List ℕ → List (List ℕ)
  | [] => []
  | j::js => tails.map (List.cons j) ++ extendPaths tails js

def paths (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d+1 => extendPaths (paths N d) (List.range N)

/-- Exact coverage of the canonical enumeration, including repeated visits. -/
theorem mem_extend (tails : List (List ℕ)) (ids xs : List ℕ) :
    xs ∈ extendPaths tails ids ↔ ∃ i ∈ ids, ∃ js ∈ tails, i::js = xs := by
  induction ids with
  | nil => simp [extendPaths]
  | cons i ids ih =>
    rw [extendPaths, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨js,hjs,he⟩ | ⟨j,hj,js,hjs,he⟩)
      · exact ⟨i, by simp, js,hjs,he⟩
      · exact ⟨j, List.mem_cons.mpr (Or.inr hj), js,hjs,he⟩
    · rintro ⟨j,hj,js,hjs,he⟩
      rcases List.mem_cons.mp hj with h | h
      · subst j
        exact Or.inl ⟨js,hjs,he⟩
      · exact Or.inr ⟨j,h,js,hjs,he⟩

theorem mem_paths (N d : ℕ) (xs : List ℕ) :
    xs ∈ paths N d ↔ xs.length = d ∧ ∀ i ∈ xs, i < N := by
  induction d generalizing xs with
  | zero => cases xs <;> simp [paths]
  | succ d ih =>
    rw [paths, mem_extend]
    cases xs with
    | nil => simp
    | cons i xs =>
      constructor
      · rintro ⟨j,hj,js,hjs,he⟩
        obtain ⟨hji,hjs'⟩ := List.cons.inj he
        subst j
        subst js
        obtain ⟨hlen,hall⟩ := (ih xs).mp hjs
        refine ⟨by simp [hlen], ?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with h | h
        · subst l
          exact List.mem_range.mp hj
        · exact hall l h
      · rintro ⟨hlen,hall⟩
        refine ⟨i, List.mem_range.mpr (hall i (by simp)), xs, (ih xs).mpr ?_, rfl⟩
        exact ⟨by simpa using hlen, fun j hj => hall j (List.mem_cons.mpr (Or.inr hj))⟩

theorem length_extend (tails : List (List ℕ)) (ids : List ℕ) :
    (extendPaths tails ids).length = ids.length * tails.length := by
  induction ids with
  | nil => simp [extendPaths]
  | cons i ids ih =>
    rw [extendPaths, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem length_paths (N d : ℕ) : (paths N d).length = N^d := by
  induction d with
  | zero => simp [paths]
  | succ d ih => rw [paths, length_extend, List.length_range, ih, pow_succ']

def gather (P : ℕ → Op V) : List ℕ → Op V
  | [] => 0
  | i::js => P i + gather P js

def walk (G : Op V) (P : ℕ → Op V) (x : V) : List ℕ → V
  | [] => x
  | i::js => G (P i (walk G P x js))

/-- The leftmost visit sends a source to the exit map. There is no
extra factor of G between that source and the detector. -/
def terminal (G : Op V) (P : ℕ → Op V) (x : V) : List ℕ → V
  | [] => 0
  | i::js => P i (walk G P x js)

theorem map_sum_list {X : Type*} (L : V →L[ℝ] H) (f : X → V) (xs : List X) :
    (xs.map (fun i => L (f i))).sum = L (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, map_add]

/-- Distribute one labelled layer, without commuting any operators. -/
theorem layer_sum (P : ℕ → Op V) (L : V →L[ℝ] H)
    (f : List ℕ → V) (g : List ℕ → H)
    (hg : ∀ i js, g (i::js) = L (P i (f js)))
    (tails : List (List ℕ)) (ids : List ℕ) :
    ((extendPaths tails ids).map g).sum = L (gather P ids (tails.map f).sum) := by
  induction ids with
  | nil => simp [extendPaths, gather]
  | cons i ids ih =>
    have he : (g ∘ List.cons i) = (fun js => L (P i (f js))) :=
      funext (hg i)
    rw [extendPaths, List.map_append, List.sum_append, List.map_map, he,
      map_sum_list L (fun js => P i (f js)), map_sum_list (P i) f, ih]
    change L (P i (tails.map f).sum) + L (gather P ids (tails.map f).sum) =
      L (P i (tails.map f).sum + gather P ids (tails.map f).sum)
    rw [map_add]

theorem walk_sum (N : ℕ) (G : Op V) (P : ℕ → Op V) (x : V) (d : ℕ) :
    ((paths N d).map (walk G P x)).sum =
      ((G.comp (gather P (List.range N)))^d) x := by
  induction d with
  | zero => simp [paths, walk]
  | succ d ih =>
    rw [paths, layer_sum P G (walk G P x) (walk G P x)
      (fun i js => by rw [walk]), ih, pow_succ'] <;> rfl

theorem terminal_sum (N : ℕ) (G : Op V) (P : ℕ → Op V) (x : V)
    (L : V →L[ℝ] H) (d : ℕ) :
    ((paths N (d+1)).map (fun js => L (terminal G P x js))).sum =
      L (gather P (List.range N) (((G.comp (gather P (List.range N)))^d) x)) := by
  rw [paths, layer_sum P L (walk G P x) (fun js => L (terminal G P x js))
    (fun i js => by rw [terminal]), walk_sum]

def tag (R i : ℕ) : ℤ := (word R)[i]?.getD 0
def signed (R : ℕ) (P : ℕ → Op V) (i : ℕ) : Op V := tag R i • P i
def contrast (R : ℕ) (P : ℕ → Op V) := gather (signed R P) (List.range (2^R))
def weight (R : ℕ) (js : List ℕ) : ℤ := (js.map (tag R)).prod

theorem weight_cons (R i : ℕ) (js : List ℕ) :
    weight R (i::js) = tag R i * weight R js := by
  simp only [weight, List.map_cons, List.prod_cons]

theorem signed_apply (R : ℕ) (P : ℕ → Op V) (i : ℕ) (v : V) :
    signed R P i v = tag R i • P i v := by
  simp only [signed, ContinuousLinearMap.smul_apply]

theorem walk_sign (R : ℕ) (G : Op V) (P : ℕ → Op V) (x : V) (js : List ℕ) :
    walk G (signed R P) x js = weight R js • walk G P x js := by
  induction js with
  | nil => simp [weight, walk]
  | cons i js ih =>
    rw [walk, signed_apply, ih, weight_cons, walk, map_zsmul,
      map_zsmul, map_zsmul, mul_smul]

theorem terminal_sign (R : ℕ) (G : Op V) (P : ℕ → Op V) (x : V) (js : List ℕ) :
    terminal G (signed R P) x js = weight R js • terminal G P x js := by
  cases js with
  | nil => simp [terminal]
  | cons i js =>
    rw [terminal, signed_apply, walk_sign, weight_cons, terminal,
      map_zsmul, mul_smul]

/-- Unsigned path value. Only the detector map carries the factorial.
At t=0 the field I+G₀ M I is independent of R and of the signs. -/
def pathValue (G₀ M : Op V) (I : V) (Y : V →L[ℝ] H) (P : ℕ → Op V)
    (d : ℕ) (js : List ℕ) : H :=
  ((d.factorial : ℝ) • exitMap Y M G₀) (terminal G₀ P (I + G₀ (M I)) js)

/-- Lines 2305–2312 and 2466–2484. Extract each product of visit signs,
including repetitions, from the actual operator coefficient. -/
theorem signed_sum (R : ℕ) (G₀ M : Op V) (I : V) (Y : V →L[ℝ] H)
    (P : ℕ → Op V) (d : ℕ) :
    ((paths (2^R) (d+1)).map (fun js =>
      weight R js • pathValue G₀ M I Y P (d+1) js)).sum =
    (((d+1).factorial : ℝ) • exitMap Y M G₀)
      (contrast R P (((G₀.comp (contrast R P))^d) (I + G₀ (M I)))) := by
  let L := ((d+1).factorial : ℝ) • exitMap Y M G₀
  let x := I + G₀ (M I)
  have he : (fun js => weight R js • pathValue G₀ M I Y P (d+1) js) =
      (fun js => L (terminal G₀ (signed R P) x js)) := by
    funext js
    rw [terminal_sign, map_zsmul] <;> rfl
  rw [he]
  exact terminal_sum (2^R) G₀ (signed R P) x L d

/-- The full jet sum, derived from a zeroth order free source formula.
This identity needs no directional propagation or cutoff estimates. -/
theorem derivative_as_paths (R : ℕ) (P : ℕ → Op V)
    (G : ℝ → Op V) (M : Op V) (I : V)
    (Y : V →L[ℝ] H) (ι : H →L[ℝ] A) (S : ℝ → A) (Sfree : A)
    (hU : IsOpen U) (h₀ : (0 : ℝ) ∈ U)
    (hG : ∀ t ∈ U, ∀ u ∈ U, ∀ x,
      G u x - G t x = (u-t) • G t (contrast R P (G u x)))
    (src : ∀ t ∈ U, S t = Sfree +
      (ι.comp Y) ((M + t • contrast R P) (total G (contrast R P) M I t)))
    (d : ℕ) :
    ι (((paths (2^R) (d+1)).map (fun js =>
      weight R js • pathValue (G 0) M I Y P (d+1) js)).sum) =
        iteratedDeriv (d+1) S 0 := by
  let Q := contrast R P
  obtain ⟨hA,hv⟩ := field_identities G Q M I hG
  have hs := source_difference G Q M I Y ι S Sfree h₀ hG src
  have h := measured_jet hU hA hv ((ι.comp (exitMap Y M (G 0))).comp Q) S hs d h₀
  rw [zero_smul, add_zero, iterate_eq] at h
  have hz : total G Q M I 0 = I + G 0 (M I) := by simp [total]
  rw [hz] at h
  rw [signed_sum, h]
  change ι (((d+1).factorial : ℝ) •
    exitMap Y M (G 0) (Q ((((G 0).comp Q)^d) (I + G 0 (M I))))) = _
  rw [map_smul] <;> rfl

/-! ## Reduction to two directional estimates on unsigned paths -/

/-- The second channel is the actual complement of the first one.
Thus the two channels never require a separate reconstruction hypothesis. -/
def channel (p a : List ℕ → H) (rev : Bool) (js : List ℕ) : H :=
  if rev then p js - a js else a js

theorem split_sum (R : ℕ) (p a : List ℕ → H) (xs : List (List ℕ)) :
    (xs.map (fun js => weight R js • p js)).sum =
      (xs.map (fun js => weight R js • channel p a false js)).sum +
      (xs.map (fun js => weight R js • channel p a true js)).sum := by
  have hs (js : List ℕ) : weight R js • p js = weight R js • channel p a false js +
      weight R js • channel p a true js := by
    change weight R js • p js = weight R js • a js + weight R js • (p js - a js)
    rw [smul_sub]
    abel
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [hs i]
    abel

/-- Lines 2466–2484, open C inputs. The same unsigned leading field must
work for every allowed tuple of a fixed multiplicity profile. Wrongly
ordered tuples contribute only their error. -/
def UnsignedControl (R d : ℕ) (rev : Bool) (u E W : List ℕ → H) : Prop :=
  (∀ xs ms js, Visits.Valid (2^R) xs ms js → xs.length = d →
    u (Visits.orient rev xs) = W (Visits.orient rev ms) + E (Visits.orient rev xs)) ∧
  (∀ xs : List ℕ, xs.length = d → (∀ i ∈ xs, i < 2^R) →
    ¬xs.Pairwise (fun i j => if rev then i ≥ j else i ≤ j) → u xs = E xs)

theorem insert_signs {R d : ℕ} {rev : Bool} {u E W : List ℕ → H}
    (h : UnsignedControl R d rev u E W) :
    VisitExpansion R d rev (fun js => weight R js • u js)
      (fun js => weight R js • E js) W := by
  constructor
  · intro xs ms js hv hd
    dsimp only
    rw [h.1 xs ms js hv hd, smul_add] <;> rfl
  · intro xs hd hi hw
    exact congrArg (fun z => weight R xs • z) (h.2 xs hd hi hw)

/-- A finite constant depending only on R. Repeated visits and repeated
letters are allowed. No sign-size or sign-decay premise is imposed. -/
def weightCost (R d : ℕ) : ℝ :=
  ∑ js ∈ (Visits.allVisits (2^R) d).toFinset, ‖(weight R js : ℝ)‖

theorem finite_weights (R : ℕ) : ∃ B : ℝ, 0 < B ∧
    ∀ d < 2*R, ∀ js ∈ Visits.allVisits (2^R) d, ‖(weight R js : ℝ)‖ ≤ B := by
  have hc (d : ℕ) : 0 ≤ weightCost R d :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let Z := ∑ d ∈ Finset.range (2*R), weightCost R d
  have hz : 0 ≤ Z := Finset.sum_nonneg (fun i _ => hc i)
  refine ⟨Z+1, by positivity, ?_⟩
  intro d hd js hj
  have h₁ : ‖(weight R js : ℝ)‖ ≤ weightCost R d :=
    Finset.single_le_sum (f := fun xs => ‖(weight R xs : ℝ)‖)
      (fun _ _ => norm_nonneg _) (List.mem_toFinset.mpr hj)
  have h₂ : weightCost R d ≤ Z :=
    Finset.single_le_sum (f := weightCost R) (fun i _ => hc i) (Finset.mem_range.mpr hd)
  exact (h₁.trans h₂).trans (le_add_of_nonneg_right zero_le_one)

/-- Lines 2298–2312 and 2466–2484. Conditional reduction of Lemma 6.2.
The explicit permutation premise links the two independently defined
enumerations. This combinatorial link is pending verification against
InstabilityVisits. There is no derivative or aggregate estimate in the
hypotheses. The propagation premise concerns unsigned individual paths.
The global constants may depend on R,J,a but precede N,k and d. -/
theorem odd_from_sources {R : ℕ} {S : ℝ → ℝ → ℝ → A} (ι : H →L[ℝ] A)
    (ordering : ∀ d : ℕ, 1 ≤ d → d < 2*R → d % 2 = 1 →
      (paths (2^R) d).Perm (Visits.allVisits (2^R) d))
    (input : ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a → ∃ C N₀ : ℝ, 0 < C ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^J),
      ∃ (U : Set ℝ) (P : ℕ → Op V) (G : ℝ → Op V) (M : Op V) (I : V)
        (Y : V →L[ℝ] H) (Sfree : A), IsOpen U ∧ (0 : ℝ) ∈ U ∧
        (∀ t ∈ U, ∀ u ∈ U, ∀ x,
          G u x - G t x = (u-t) • G t (contrast R P (G u x))) ∧
        (∀ t ∈ U, S N k t = Sfree +
          (ι.comp Y) ((M + t • contrast R P) (total G (contrast R P) M I t))) ∧
        ∀ d : ℕ, 1 ≤ d → d < 2*R → d % 2 = 1 →
          ∃ (u₀ : List ℕ → H) (E W : Bool → List ℕ → H), ∀ rev : Bool,
          UnsignedControl R d rev (channel (pathValue (G 0) M I Y P d) u₀ rev)
            (E rev) (W rev) ∧
          ∀ xs ∈ Visits.allVisits (2^R) d, ‖E rev xs‖ ≤ C * N^(-a)) :
    OddVariationsGoal R S ι := by
  intro J hJ a ha
  obtain ⟨B,hB,hweights⟩ := finite_weights R
  obtain ⟨C,N₀,hC,hN₀,hdata⟩ := input J hJ a ha
  let D := (2^R : ℕ)^(2*R)
  have hD : 0 < (D:ℝ) := by unfold D; positivity
  refine ⟨2 * (D:ℝ) * B * C, N₀, by positivity, hN₀, ?_⟩
  intro N hN k hk d hd hd' ho
  have hp : 0 < N := zero_lt_one.trans_le (hN₀.trans hN)
  obtain ⟨U,P,G,M,I,Y,Sfree,hU,h₀,hG,hsrc,hpaths⟩ := hdata N hN k hk
  obtain ⟨u₀,E,W,hEW⟩ := hpaths d hd hd' ho
  let p := pathValue (G 0) M I Y P d
  let xs := Visits.allVisits (2^R) d
  have he : ι ((xs.map (fun js => weight R js • p js)).sum) =
      iteratedDeriv d (S N k) 0 := by
    have heq := (ordering d hd hd' ho).map (fun js => weight R js • p js)
    unfold xs
    rw [← heq.sum_eq]
    unfold p
    cases d with
    | zero => omega
    | succ n => exact derivative_as_paths R P G M I Y ι (S N k) Sfree hU h₀ hG hsrc n
  rw [split_sum R p u₀] at he
  have hdD : (↑((2^R)^d : ℕ) : ℝ) ≤ D := by
    exact_mod_cast (show (2^R : ℕ)^d ≤ D from Nat.pow_le_pow_right (by positivity) hd'.le)
  have bound (rev : Bool) :
      ‖(xs.map (fun js => weight R js • channel p u₀ rev js)).sum‖ ≤
        (D:ℝ) * (B * (C * N^(-a))) := by
    have hE (js : List ℕ) (hj : js ∈ Visits.allVisits (2^R) d) :
        ‖weight R js • E rev js‖ ≤ B * (C * N^(-a)) := by
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul]
      exact mul_le_mul (hweights d hd' js hj) ((hEW rev).2 js hj) (norm_nonneg _) hB.le
    exact (single_path_bound ho hd' (insert_signs (hEW rev).1) hE).trans
      (mul_le_mul_of_nonneg_right hdD (by positivity))
  refine ⟨_, he, ?_⟩
  exact (norm_add_le _ _).trans ((add_le_add (bound false) (bound true)).trans_eq (by ring))

#print axioms source_difference
#print axioms field_remainder
#print axioms source_remainder
#print axioms tail_bound
#print axioms tail_tendsto
#print axioms mem_extend
#print axioms mem_paths
#print axioms length_extend
#print axioms length_paths
#print axioms map_sum_list
#print axioms layer_sum
#print axioms walk_sum
#print axioms terminal_sum
#print axioms weight_cons
#print axioms signed_apply
#print axioms walk_sign
#print axioms terminal_sign
#print axioms signed_sum
#print axioms derivative_as_paths
#print axioms split_sum
#print axioms insert_signs
#print axioms finite_weights
#print axioms odd_from_sources

end Helmholtz.Instability.FirstBorn
end
