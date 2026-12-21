import Helmholtz.Instability
import Helmholtz.OriginalInstability

/-!
Section 6, lines 2306–2311 and 2427–2484 of the cfca6635 manuscript.
A path is read in physical time. The transfer estimates are used only on
profiles obtained by finitely many diagonal and strict steps from one seed.
No full-path approximation, common amplitude by multiplicity, cancellation,
or small derivative is assumed.
-/
noncomputable section
namespace Helmholtz.Instability.Patch
open Helmholtz2D.Signs Helmholtz.Instability.Visits
open scoped Topology Classical
open MeasureTheory

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev follows (rev : Bool) (i j : ℕ) : Prop := if rev then i ≥ j else i ≤ j
def sgn (r i : ℕ) : ℤ := (word r)[i]?.getD 0
def signsOf (r : ℕ) (xs : List ℕ) : ℤ := (xs.map (sgn r)).prod

/-- Lines 2240 and 2473, C. The exact sign convention of the original word. -/
theorem sign_unit (r i : ℕ) (hi : i < 2^r) : sgn r i = 1 ∨ sgn r i = -1 := by
  have h (n : ℕ) : ∀ a ∈ word n, a = 1 ∨ a = -1 := by
    induction n with
    | zero => simp [word]
    | succ n ih =>
      intro a ha
      rw [word, List.mem_append] at ha
      rcases ha with ha | ha
      · exact ih _ ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rcases ih _ hb with h | h <;> simp [h]
  have il : i < (word r).length := by rwa [word_length]
  simpa [sgn, List.getElem?_eq_getElem il] using h r _ (List.getElem_mem il)

/-- Lines 2472–2482, C. Local profiles encountered on good paths. -/
inductive Orbit (seed : Y) (D J : Y → Y) : ℕ → Y → Prop
  | initial : Orbit seed D J 0 seed
  | stay {m y} : Orbit seed D J m y → Orbit seed D J (m+1) (D y)
  | jump {m y} : Orbit seed D J m y → Orbit seed D J (m+1) (J y)

def step (D J : Y → Y) (i j : ℕ) (y : Y) := if i = j then D y else J y

def walk (rev : Bool) (D J : Y → Y) (endValue : Y → ℂ) :
    ℕ → List ℕ → Y → ℂ
  | _, [], y => endValue y
  | i, j::js, y =>
    if follows rev i j then walk rev D J endValue j js (step D J i j y) else 0

def model (rev : Bool) (D J : Y → Y) (endValue : Y → ℂ) (seed : Y) : List ℕ → ℂ
  | [] => 0
  | i::js => walk rev D J endValue i js seed

def folded (D J : Y → Y) (endValue : Y → ℂ) : List ℕ → Y → ℂ
  | [], _ => 0
  | m::ms, y =>
    let z := (D^[m-1]) y
    if ms = [] then endValue z else folded D J endValue ms (J z)

section Schedules
variable (rev : Bool) (D J : Y → Y) (endValue : Y → ℂ)

/-- Lines 2433 and 2472, C. A single forbidden adjacent step kills the
model. Transitivity also catches non-adjacent inversions. -/
theorem wrong_order (xs : List ℕ) (seed : Y)
    (h : ¬xs.Pairwise (follows rev)) : model rev D J endValue seed xs = 0 := by
  have aux (i : ℕ) (js : List ℕ) (y : Y)
      (hn : ¬(i::js).Pairwise (follows rev)) : walk rev D J endValue i js y = 0 := by
    induction js generalizing i y with
    | nil => simp at hn
    | cons j js ih =>
      rw [walk]
      split
      next hij =>
        apply ih
        intro ht
        apply hn
        refine List.pairwise_cons.mpr ⟨?_,ht⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hij
        have hjl := (List.pairwise_cons.mp ht).1 l hl
        cases rev <;> simp only [follows, Bool.false_eq_true, if_false, if_true] at * <;> omega
      next => rfl
  cases xs with
  | nil => rfl
  | cons i js => exact aux i js seed h

/-- Lines 2473–2474, C. A stay at one patch applies D once, including
when all visits are to that patch. -/
theorem repeated (i m : ℕ) (js : List ℕ) (y : Y) :
    walk rev D J endValue i (List.replicate m i ++ js) y =
      walk rev D J endValue i js ((D^[m]) y) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    have hii : follows rev i i := by cases rev <;> simp [follows]
    rw [List.replicate_succ, List.cons_append, walk, if_pos hii,
      step, if_pos rfl, ih, Function.iterate_succ_apply]

/-- Lines 2472–2482, C. Derive the common noncommuting composition from
the two step types. The labels themselves have disappeared. -/
theorem by_multiplicity {ms js : List ℕ}
    (hp : ∀ m ∈ ms, 0 < m) (hl : js.length = ms.length)
    (ho : js.Pairwise (fun i j => follows rev i j ∧ i ≠ j)) (y : Y) :
    model rev D J endValue y (expand ms js) = folded D J endValue ms y := by
  induction ms generalizing js y with
  | nil => rfl
  | cons m ms ih =>
    cases js with
    | nil => simp at hl
    | cons i js =>
      have hm := hp m (by simp)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hms : ∀ l ∈ ms, 0 < l := fun l h => hp l (by simp [h])
      have hlen : js.length = ms.length := by simpa using hl
      obtain ⟨hi,ho'⟩ := List.pairwise_cons.mp ho
      have aux := ih hms hlen ho' (J ((D^[m]) y))
      rw [expand, List.replicate_succ, List.cons_append, model, repeated, folded]
      cases ms with
      | nil => simp [expand, walk]
      | cons l ls =>
        cases js with
        | nil => simp at hlen
        | cons j js =>
          obtain ⟨hij,hne⟩ := hi j (by simp)
          have hl' := hms l (by simp)
          obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl'.ne'
          simp only [expand, List.replicate_succ, List.cons_append, model] at aux
          simp only [expand, List.replicate_succ, List.cons_append, List.cons_ne_nil, if_false,
            Nat.succ_sub_one, walk, if_pos hij, step, if_neg hne]
          exact aux

/-- Lines 2475–2482, C. Express the local model in the original sign
basis. This derives VisitExpansion without a path-wise common term input. -/
theorem derive_expansion (r d : ℕ) (seed : Y) (W : List ℕ → ℂ) :
    VisitExpansion r d rev W
      (fun xs => W xs - signsOf r xs • model rev D J endValue seed xs)
      (fun ms => folded D J endValue ms seed) := by
  constructor
  · intro xs ms js hv _
    have horder : (orient rev js).Pairwise (fun i j => follows rev i j ∧ i ≠ j) := by
      cases rev <;> simp only [orient, follows, Bool.false_eq_true, if_false, if_true,
        List.pairwise_reverse] <;> exact hv.increasing.imp (by intros; omega)
    have hlength : (orient rev js).length = (orient rev ms).length := by
      cases rev <;> simp [orient, hv.size]
    have hpositive : ∀ m ∈ orient rev ms, 0 < m := by
      cases rev <;> simpa [orient] using hv.positive
    have e : model rev D J endValue seed (orient rev xs) =
        folded D J endValue (orient rev ms) seed := by
      rw [← hv.expands, orient_expand rev hv.size]
      exact by_multiplicity rev D J endValue hpositive hlength horder seed
    simp only [e, signsOf]
    rw [add_comm]
    exact (sub_add_cancel _ _).symm
  · intro xs _ _ h
    simp only [wrong_order rev D J endValue xs seed h, smul_zero, sub_zero]

end Schedules

/-- The evaluator of all later patches. The first patch has already
acted on the incident field. -/
def remaining (G : X →L[ℝ] X) (P : ℕ → X →L[ℝ] X) (B : X →L[ℝ] ℂ) :
    List ℕ → X →L[ℝ] ℂ
  | [] => B
  | j::js => (remaining G P B js).comp ((P j).comp G)

def term (G : X →L[ℝ] X) (P : ℕ → X →L[ℝ] X) (B : X →L[ℝ] ℂ)
    (u : X) (xs : List ℕ) : ℂ := B (Visits.interaction 1 G P xs u)

/-- Lines 2306–2311 and 2472, C. Identify the evaluator with the actual
noncommutative operator word in the order used by born_visits. -/
theorem term_cons (G : X →L[ℝ] X) (P : ℕ → X →L[ℝ] X) (B : X →L[ℝ] ℂ)
    (u : X) (i : ℕ) (js : List ℕ) :
    term G P B u (i::js) = remaining G P B js (P i u) := by
  induction js generalizing u i with
  | nil => simp [term, Visits.interaction, remaining]
  | cons j js ih =>
    unfold term
    rw [Visits.interaction]
    exact ih (G (P i u)) j

/-- Lines 2306–2311, C. Exact expansion of the full coefficient before
any microlocal decomposition. No order restriction on paths is used. -/
theorem full_sum (G : X →L[ℝ] X) (P : ℕ → X →L[ℝ] X) (B : X →L[ℝ] ℂ)
    (u : X) (M n : ℕ) :
    B (patchSum M P (((G.comp (patchSum M P)) ^ n) u)) =
      ((allVisits M (n+1)).map (term G P B u)).sum := by
  have h := born_visits (1 : X →L[ℝ] X) G 1 P M n
  simp only [one_mul, mul_one] at h
  have ev (paths : List (List ℕ)) :
      B (((paths.map (Visits.interaction 1 G P)).sum) u) =
        (paths.map (term G P B u)).sum := by
    induction paths with
    | nil => simp
    | cons xs paths ih =>
      rw [List.map_cons, List.sum_cons, ContinuousLinearMap.add_apply, map_add, ih,
        List.map_cons, List.sum_cons]
      rfl
  change B ((patchSum M P * (G * patchSum M P)^n) u) = _
  rw [h, ev]

section Integral
open Original

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def patchIntegral (k : ℝ) (w v : Lp ℂ 2 μ) (G : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ)
    (P : ℕ → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) (xs : List ℕ) : ℂ :=
  farConstant k * ∫ y, w y * Visits.interaction 1 G P xs v y ∂μ

/-- Lines 2306–2311 and 2472–2474, C. The bilinear integral of a single
word uses the same observation map as the full derivative. -/
theorem disk_term_eq (k : ℝ) (w v : Lp ℂ 2 μ) (G : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ)
    (P : ℕ → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) (xs : List ℕ) :
    term G P (observation k w 1) v xs = patchIntegral k w v G P xs := by
  have h₁ : ∀ z : Lp ℂ 2 μ, ∀ᵐ y ∂μ,
      (1 : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) z y = ((1 : ℝ) : ℂ) * z y := by
    intro z
    filter_upwards with y
    simp
  unfold term patchIntegral
  rw [observation_eq k w _ 1 (fun _ => 1) h₁]
  simp

/-- Lines 2306–2311 and 2472–2483, C. For the disk take μ to be restricted
Lebesgue measure. Derive the sum of path integrals directly from the
two-medium far-field identity, before choosing any cone or projection. -/
theorem integral_paths (k : ℝ) (w u : Lp ℂ 2 μ)
    (G : ℝ → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) (Q M : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ)
    (P : ℕ → Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) (r n : ℕ)
    (hQ : Q = patchSum (2^r) P)
    (q : Ω → ℝ) (hq : ∀ z, ∀ᵐ y ∂μ, Q z y = (q y : ℂ) * z y)
    {U : Set ℝ} (hU : IsOpen U) (h₀ : (0 : ℝ) ∈ U)
    (hG : ∀ b ∈ U, ∀ s ∈ U, ∀ x,
      G s x - G b x = (s-b) • G b (Q (G s x)))
    (F : ℝ → ℂ)
    (difference : ∀ t ∈ U, F 0 - F t = farConstant k *
      ∫ y, (-((t : ℂ) * q y)) * w y * total G Q M u t y ∂μ) :
    iteratedDeriv (n+1) F 0 =
      ((n+1).factorial : ℂ) * ((allVisits (2^r) (n+1)).map
        (patchIntegral k w (total G Q M u 0) (G 0) P)).sum := by
  rw [directional_born k w u G Q M q hq hU h₀ hG F difference n, mul_assoc,
    ← observation_eq k w _ Q q hq]
  congr 1
  change observation k w 1 (Q ((((G 0).comp Q)^n) (total G Q M u 0))) = _
  rw [hQ, full_sum]
  exact congrArg List.sum (List.map_congr_left (fun xs _ => disk_term_eq k w _ _ _ xs))

end Integral

/-- Single-step analytic inputs, lines 2427–2479. In the application
P i is the signed multiplier, and L i embeds a profile in the i-th patch
with its incoming half-turn phase already attached. D and J include q.
Only the depth-n profiles are paired at the end. -/
structure Steps (r n : ℕ) (rev : Bool) (G : X →L[ℝ] X)
    (P : ℕ → X →L[ℝ] X) (B : X →L[ℝ] ℂ) (u : X) (seed : Y)
    (L : ℕ → Y → X) (D J : Y → Y) (endValue : Y → ℂ) (ε : ℝ) : Prop where
  incoming : ∀ i < 2^r, ‖P i u - sgn r i • L i seed‖ ≤ ε
  detector : ∀ i < 2^r, ∀ y, Orbit seed D J n y → ‖B (L i y) - endValue y‖ ≤ ε
  transition : ∀ m < n, ∀ y, Orbit seed D J m y → ∀ i < 2^r, ∀ j < 2^r,
    ‖P j (G (L i y)) - (if follows rev i j then
      sgn r j • L j (step D J i j y) else 0)‖ ≤ ε

def turn (rev : Bool) (i : ℕ) : ℤ := if rev then -(i : ℤ) else i

/-- Lines 2431–2438, 2455–2459 and 2466–2479, C. Attach the incoming
phase to each lifted profile. The factors for a forward or backward
jump telescope at that edge and the last pairing removes the residual
phase. Complex linearity is used before restriction to real scalars. -/
theorem phase_steps [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X]
    (r n : ℕ) (rev : Bool) (G : X →L[ℂ] X) (P : ℕ → X →L[ℂ] X)
    (B : X →L[ℂ] ℂ) (u : X) (seed : Y) (S : ℕ → Y → X)
    (D J : Y → Y) (z : Y → ℂ) (c : ℂ) (hc : ‖c‖ = 1) (ε : ℝ)
    (entry : ∀ i < 2^r, ‖P i u - sgn r i • (c ^ turn rev i • S i seed)‖ ≤ ε)
    (exit : ∀ i < 2^r, ∀ y, Orbit seed D J n y →
      ‖B (S i y) - c ^ (-turn rev i) * z y‖ ≤ ε)
    (travel : ∀ m < n, ∀ y, Orbit seed D J m y → ∀ i < 2^r, ∀ j < 2^r,
      ‖P j (G (S i y)) - (if follows rev i j then sgn r j •
        (c ^ (turn rev j - turn rev i) • S j (step D J i j y)) else 0)‖ ≤ ε) :
    Steps r n rev (G.restrictScalars ℝ) (fun i => (P i).restrictScalars ℝ)
      (B.restrictScalars ℝ) u seed (fun i y => c ^ turn rev i • S i y) D J z ε := by
  have hc₀ : c ≠ 0 := by
    intro h
    simp [h] at hc
  have hunit (m : ℤ) : ‖c ^ m‖ = 1 := by rw [norm_zpow, hc, one_zpow]
  refine ⟨entry, ?_, ?_⟩
  · intro i hi y hy
    change ‖B (c ^ turn rev i • S i y) - z y‖ ≤ ε
    have he : ‖c ^ turn rev i * (B (S i y) - c ^ (-turn rev i) * z y)‖ ≤ ε := by
      rw [norm_mul, hunit, one_mul]
      exact exit i hi y hy
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ hc₀, add_neg_cancel, zpow_zero, one_mul] at he
    rw [map_smul, smul_eq_mul]
    exact he
  · intro m hm y hy i hi j hj
    change ‖P j (G (c ^ turn rev i • S i y)) - (if follows rev i j then
      sgn r j • (c ^ turn rev j • S j (step D J i j y)) else 0)‖ ≤ ε
    have he : ‖c ^ turn rev i • (P j (G (S i y)) - (if follows rev i j then
        sgn r j • (c ^ (turn rev j - turn rev i) • S j (step D J i j y))
        else 0))‖ ≤ ε := by
      rw [norm_smul, hunit, one_mul]
      exact travel m hm y hy i hi j hj
    rw [smul_sub] at he
    rw [map_smul, map_smul]
    by_cases hij : follows rev i j
    · have hu : c ^ turn rev i * c ^ (turn rev j - turn rev i) = c ^ turn rev j := by
        rw [← zpow_add₀ hc₀]
        congr 1
        omega
      rcases sign_unit r j hj with hs | hs <;> simpa [hij, hs, smul_smul, hu] using he
    · simpa [hij] using he

section Quantitative
variable {r n : ℕ} {rev : Bool} {D J : Y → Y} {endValue : Y → ℂ}
    {G : X →L[ℝ] X} {P : ℕ → X →L[ℝ] X} {B : X →L[ℝ] ℂ}
    {u : X} {seed : Y} {L : ℕ → Y → X} {K ε : ℝ}

/-- Lines 2286–2294 and 2483, C. Propagate one error through the
remaining fields and the test operator, with all losses explicit. -/
theorem remaining_bound (hK : 1 ≤ K) (hb : ‖B‖ ≤ K)
    (hp : ∀ i < 2^r, ‖(P i).comp G‖ ≤ K) (xs : List ℕ)
    (hx : ∀ i ∈ xs, i < 2^r) :
    ‖remaining G P B xs‖ ≤ K^(xs.length+1) := by
  have hk := zero_le_one.trans hK
  induction xs with
  | nil => simpa [remaining] using hb
  | cons j js ih =>
    rw [remaining, List.length_cons, pow_succ K (js.length+1)]
    exact ((remaining G P B js).opNorm_comp_le _).trans
      (mul_le_mul (ih fun i h => hx i (by simp [h])) (hp j (hx j (by simp)))
        (norm_nonneg _) (by positivity))

/-- Lines 2472–2483, C. One error split in the complex detector. -/
theorem split_error (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- Lines 2472–2483, C. Each allowed step has one fresh error. The
first forbidden step needs no bound on a model for its successors. -/
theorem walk_error (hK : 1 ≤ K) (hε : 0 ≤ ε) (hb : ‖B‖ ≤ K)
    (hp : ∀ i < 2^r, ‖(P i).comp G‖ ≤ K)
    (h : Steps r n rev G P B u seed L D J endValue ε)
    (i : ℕ) (hi : i < 2^r) (js : List ℕ) (hj : ∀ j ∈ js, j < 2^r)
    (m : ℕ) (hlen : m + js.length = n) (y : Y) (hy : Orbit seed D J m y) :
    ‖remaining G P B js (L i y) -
      signsOf r js • walk rev D J endValue i js y‖ ≤
        (js.length + 1 : ℝ) * (K^(n+1) * ε) := by
  have hk := zero_le_one.trans hK
  have hε' : ε ≤ K^(n+1) * ε := le_mul_of_one_le_left hε (one_le_pow₀ hK)
  induction js generalizing i y m with
  | nil =>
    have hm : m = n := by simpa using hlen
    subst m
    simpa [remaining, walk, signsOf] using (h.detector i hi y hy).trans hε'
  | cons j js ih =>
    have hj₀ := hj j (by simp)
    have hj' : ∀ l ∈ js, l < 2^r := fun l hl => hj l (by simp [hl])
    have hn : m < n := by simp only [List.length_cons] at hlen; omega
    let T := remaining G P B js
    have ht : ‖T‖ ≤ K^(n+1) :=
      (remaining_bound hK hb hp js hj').trans
        (pow_le_pow_right₀ hK (by simp only [List.length_cons] at hlen; omega))
    let w := P j (G (L i y))
    let z := if follows rev i j then sgn r j • L j (step D J i j y) else (0 : X)
    have he : ‖T w - T z‖ ≤ K^(n+1) * ε := by
      rw [← map_sub]
      exact (T.le_opNorm _).trans
        (mul_le_mul ht (h.transition m hn y hy i hi j hj₀) (norm_nonneg _) (by positivity))
    have hr : ‖T z - signsOf r (j::js) • walk rev D J endValue i (j::js) y‖ ≤
        (js.length + 1 : ℝ) * (K^(n+1) * ε) := by
      by_cases hij : follows rev i j
      · have hy' : Orbit seed D J (m+1) (step D J i j y) := by
          unfold step
          split
          · exact .stay hy
          · exact .jump hy
        have hh := ih j hj₀ hj' (m+1) (by simp only [List.length_cons] at hlen; omega)
          _ hy'
        have hz : z = sgn r j • L j (step D J i j y) := if_pos hij
        rw [hz, map_zsmul, walk, if_pos hij, show signsOf r (j::js) =
          sgn r j * signsOf r js by simp [signsOf], mul_smul, ← smul_sub]
        rcases sign_unit r j hj₀ with hs | hs <;>
          simpa only [hs, T, neg_smul, one_smul, norm_neg] using hh
      · have hz : z = 0 := if_neg hij
        rw [hz, map_zero, walk, if_neg hij, smul_zero, sub_zero, norm_zero]
        positivity
    change ‖T w - _‖ ≤ _
    refine (split_error (T w) (T z) _).trans
      ((add_le_add he hr).trans ?_)
    rw [List.length_cons, Nat.cast_succ]
    exact le_of_eq (by ring)


/-- Lines 2466–2483, C. At a fixed odd order, sum all paths including
contrary ones. The proof derives the common value from the one-step estimates. -/
theorem cone_bound (hK : 1 ≤ K) (hε : 0 ≤ ε) (hb : ‖B‖ ≤ K)
    (hp : ∀ i < 2^r, ‖(P i).comp G‖ ≤ K)
    (h : Steps r n rev G P B u seed L D J endValue ε)
    (ho : (n+1)%2 = 1) (hn : n+1 < 2*r) :
    ‖B (patchSum (2^r) P (((G.comp (patchSum (2^r) P)) ^ n) u))‖ ≤
      (↑((2^r)^(n+1) : ℕ) : ℝ) * (((n : ℝ) + 2) * (K^(n+1) * ε)) := by
  have hk := zero_le_one.trans hK
  rw [full_sum]
  refine single_path_bound ho hn
    (derive_expansion rev D J endValue r (n+1) seed (term G P B u)) ?_
  intro xs hxs
  obtain ⟨hlen, hi⟩ := (mem_allVisits _ _ _).mp hxs
  cases xs with
  | nil => simp at hlen
  | cons i js =>
    have hj : js.length = n := by simpa using hlen
    have hj' : ∀ j ∈ js, j < 2^r := fun j hh => hi j (by simp [hh])
    have hi' := hi i (by simp)
    let T := remaining G P B js
    have ht : ‖T‖ ≤ K^(n+1) := by simpa [hj, T] using remaining_bound hK hb hp js hj'
    have he : ‖T (P i u) - T (sgn r i • L i seed)‖ ≤ K^(n+1) * ε := by
      rw [← map_sub]
      exact (T.le_opNorm _).trans
        (mul_le_mul ht (h.incoming i hi') (norm_nonneg _) (by positivity))
    have hr : ‖T (sgn r i • L i seed) -
        signsOf r (i::js) • model rev D J endValue seed (i::js)‖ ≤
        ((n : ℝ) + 1) * (K^(n+1) * ε) := by
      have hh := walk_error hK hε hb hp h i hi' js hj' 0 (by simpa using hj) seed .initial
      rw [map_zsmul, model, show signsOf r (i::js) =
        sgn r i * signsOf r js by simp [signsOf], mul_smul, ← smul_sub]
      rcases sign_unit r i hi' with hs | hs <;>
        simpa only [hs, T, hj, neg_smul, one_smul, norm_neg] using hh
    rw [term_cons]
    refine (split_error (T (P i u)) (T (sgn r i • L i seed)) _).trans
      ((add_le_add he hr).trans ?_)
    exact le_of_eq (by ring)

end Quantitative

/-- Lines 2306–2312 and 2461–2484, C. Use the very same Q, resolvent
and measurement as in the differential identity. The off-cone estimate
is isolated because sign cancellation concerns the two axial cones only.
No approximation of a full axial path is assumed. -/
theorem coefficient_bound {U : Set ℝ} (hU : IsOpen U) (h₀ : (0 : ℝ) ∈ U)
    (r n : ℕ) (ho : (n+1)%2 = 1) (hn : n+1 < 2*r)
    (G : ℝ → X →L[ℝ] X) (P : ℕ → X →L[ℝ] X) (Q M : X →L[ℝ] X)
    (u : X) (B : X →L[ℝ] ℂ) (F : ℝ → ℂ)
    (hQ : Q = patchSum (2^r) P)
    (hG : ∀ b ∈ U, ∀ s ∈ U, ∀ x, G s x - G b x = (s-b) • G b (Q (G s x)))
    (hF : ∀ t ∈ U, F t = F 0 + t • B (Q (Original.total G Q M u t)))
    {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) (hb : ‖B‖ ≤ K)
    (hp : ∀ i < 2^r, ‖(P i).comp (G 0)‖ ≤ K)
    (axial : Bool → X) (off : X)
    (splitField : Original.total G Q M u 0 = axial false + axial true + off)
    (away : ‖B (Q ((((G 0).comp Q)^n) off))‖ ≤ ε)
    (steps : ∀ rev : Bool, ∃ (seed : Y) (L : ℕ → Y → X) (D J : Y → Y) (z : Y → ℂ),
      Steps r n rev (G 0) P B (axial rev) seed L D J z ε) :
    ‖iteratedDeriv (n+1) F 0‖ ≤
      ((n+1).factorial : ℝ) *
        (2 * ((↑((2^r)^(n+1) : ℕ) : ℝ) * (((n : ℝ) + 2) * (K^(n+1) * ε))) + ε) := by
  have axial_bound (b : Bool) :
      ‖B (Q ((((G 0).comp Q)^n) (axial b)))‖ ≤
        (↑((2^r)^(n+1) : ℕ) : ℝ) * (((n : ℝ) + 2) * (K^(n+1) * ε)) := by
    obtain ⟨s,L,D,J,z,h⟩ := steps b
    rw [hQ]
    exact cone_bound hK hε hb hp h ho hn
  have hf := Original.born_at_zero G Q M u hU h₀ hG (B.comp Q) F hF n
  rw [hf, norm_smul, Real.norm_of_nonneg (by positivity), ContinuousLinearMap.comp_apply,
    splitField]
  simp only [map_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_add_le _ _).trans (add_le_add ?_ away)
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (axial_bound false) (axial_bound true))


/-- Lines 2313–2317 and 2483, C. Absorb every polynomial loss by
asking for one stronger order before taking the N threshold. -/
theorem shift_order (r p d : ℕ) (hd : d ≤ 2*r) {A C E N : ℝ}
    (hc : 1 ≤ C) (he : 0 ≤ E) (hn : 1 ≤ N) :
    (C * N^p)^d * (E * N^(-(A + ((p*(2*r) : ℕ) : ℝ)))) ≤
      (C^(2*r)*E) * N^(-A) := by
  have hn' := zero_lt_one.trans_le hn
  have hK : 1 ≤ C * N^p := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hn)
  have ht := pow_le_pow_right₀ hK hd
  refine (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ E * N^(-(A + ((p*(2*r) : ℕ) : ℝ))))).trans ?_
  apply le_of_eq
  rw [mul_pow, ← pow_mul, ← Real.rpow_natCast N (p*(2*r))]
  have hu : N ^ (((p*(2*r) : ℕ) : ℝ)) * N^(-(A + ((p*(2*r) : ℕ) : ℝ))) =
      N^(-A) := by
    rw [← Real.rpow_add hn']
    congr 1
    ring
  rw [← hu]
  ring

/-- Lines 2298–2317 and 2427–2484, C. F N k ω t denotes the normalized
directional scattering kernel at perturbation t. The prefactor can be
included in B. The base operators are fixed before choosing the order n.
The assumed entry, exit and individual transition estimates still require
the paper's propagation, and the off-axis term requires its separate
nonstationary argument. No smallness assumption is made on any jet. -/
theorem uniform_directional {Ω : Type*} (r : ℕ) (F : ℝ → ℝ → Ω → ℝ → ℂ)
    (input : ∀ j : ℕ, 3 ≤ j → ∀ a : ℝ, 0 < a →
      ∃ C E N₀ : ℝ, 1 ≤ C ∧ 0 < E ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Set.Icc (N^2) (N^j), ∀ ω : Ω,
      ∃ (U : Set ℝ) (G : ℝ → X →L[ℝ] X) (P : ℕ → X →L[ℝ] X)
        (Q M : X →L[ℝ] X) (u off : X) (axial : Bool → X) (B : X →L[ℝ] ℂ),
        IsOpen U ∧ 0 ∈ U ∧ Q = patchSum (2^r) P ∧
        (∀ b ∈ U, ∀ s ∈ U, ∀ x, G s x - G b x = (s-b) • G b (Q (G s x))) ∧
        (∀ t ∈ U, F N k ω t = F N k ω 0 + t • B (Q (Original.total G Q M u t))) ∧
        ‖B‖ ≤ C * N^(3*j) ∧
        (∀ i < 2^r, ‖(P i).comp (G 0)‖ ≤ C * N^(3*j)) ∧
        Original.total G Q M u 0 = axial false + axial true + off ∧
        ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
        ‖B (Q ((((G 0).comp Q)^n) off))‖ ≤ E*N^(-a) ∧
        ∀ rev : Bool, ∃ (seed : Y) (L : ℕ → Y → X) (D J : Y → Y) (z : Y → ℂ),
          Steps r n rev (G 0) P B (axial rev) seed L D J z (E*N^(-a))) :
    ∀ j : ℕ, 3 ≤ j → ∀ a : ℝ, 0 < a → ∃ C N₀ : ℝ, 0 < C ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Set.Icc (N^2) (N^j), ∀ ω : Ω,
      ∀ d : ℕ, 1 ≤ d → d < 2*r → d%2 = 1 →
        ‖iteratedDeriv d (F N k ω) 0‖ ≤ C * N^(-a) := by
  intro j hj a ha
  -- The normalized detector costs k² and its testing field can cost k.
  let p := 3*j
  let b : ℝ := a + ((p*(2*r) : ℕ) : ℝ)
  have hab : a ≤ b := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨C,E,N₀,hC,hE,hN₀,hdata⟩ := input j hj b (ha.trans_le hab)
  let count : ℝ := (((2^r)^(2*r) : ℕ) : ℝ)
  let factor : ℝ := ((2*r).factorial : ℝ)
  let lengthBound : ℝ := (↑(2*r : ℕ) : ℝ) + 2
  let c := factor * (2 * (count * (lengthBound * (C^(2*r)*E))) + E)
  have hc₀ := zero_lt_one.trans_le hC
  have hcount : 0 < count := by unfold count; positivity
  have hfactor : 0 < factor := by
    unfold factor
    exact_mod_cast Nat.factorial_pos (2*r)
  have hlen : 0 < lengthBound := by unfold lengthBound; positivity
  refine ⟨c,N₀,by unfold c; positivity,hN₀,?_⟩
  intro N hN k hk ω d hd hd' ho
  have hn := hN₀.trans hN
  have hn₀ := zero_lt_one.trans_le hn
  obtain ⟨U,G,P,Q,M,u,off,axial,B,hU,h₀,hQ,hG,hF,hB,hP,hsplit,hstep⟩ :=
    hdata N hN k hk ω
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨hAway,hAxial⟩ := hstep n ho hd'
    have hK : 1 ≤ C * N^(3*j) := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hn)
    have hε : 0 < E * N^(-b) := by positivity
    have hbound := coefficient_bound hU h₀ r n ho hd' G P Q M u B (F N k ω) hQ hG hF
      hK hε.le hB hP axial off hsplit hAway hAxial
    have hf : ((n+1).factorial : ℝ) ≤ factor := by
      unfold factor
      exact_mod_cast Nat.factorial_le hd'.le
    have hncount : (↑((2^r)^(n+1) : ℕ) : ℝ) ≤ count := by
      unfold count
      exact_mod_cast Nat.pow_le_pow_right (by positivity : 0 < 2^r) hd'.le
    have hlen' : (n : ℝ) + 2 ≤ lengthBound :=
      add_le_add (Nat.cast_le.mpr (show n ≤ 2*r by omega)) le_rfl
    have herr : E * N^(-b) ≤ E * N^(-a) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hab)) hE.le
    have hshift := shift_order (A := a) r p (n+1) hd'.le hC hE.le hn
    have hterm := mul_le_mul hlen' hshift (by positivity) hlen.le
    have hboth := mul_le_mul hncount hterm (by positivity) hcount.le
    have htotal := add_le_add (mul_le_mul_of_nonneg_left hboth (by norm_num : (0:ℝ) ≤ 2)) herr
    refine hbound.trans ((mul_le_mul hf htotal (by positivity) hfactor.le).trans ?_)
    exact le_of_eq (by unfold c; ring)

/-- Lines 2483–2484, C. Integrate the directional derivative in the two
angular variables with the actual finite measure. Measurability is explicit.
This estimates the kernel norm and does not assume HS differentiability. -/
theorem angular_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (f : Ω → ℂ) (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ ω, ‖f ω‖ ≤ C) :
    ∃ w : Lp ℂ 2 μ, (w : Ω → ℂ) =ᵐ[μ] f ∧
      ‖w‖ ≤ C * Real.sqrt (μ.real Set.univ) := by
  have hm : MemLp f 2 μ :=
    MemLp.of_bound hf C (Filter.Eventually.of_forall hb)
  let w := hm.toLp f
  have he : (w : Ω → ℂ) =ᵐ[μ] f := hm.coeFn_toLp
  have hμ : μ Set.univ ≠ ⊤ := measure_ne_top μ _
  let v := indicatorConstLp 2 MeasurableSet.univ hμ C
  have hv : (v : Ω → ℝ) =ᵐ[μ] Set.univ.indicator (fun _ => C) :=
    indicatorConstLp_coeFn
  refine ⟨w,he,?_⟩
  calc
    _ ≤ ‖v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [he, hv] with x hx hy
      rw [hx, hy, Set.indicator_of_mem (Set.mem_univ _), Real.norm_of_nonneg hc]
      exact hb x
    _ = _ := by
      unfold v
      rw [norm_indicatorConstLp (by norm_num) (by simp), Real.sqrt_eq_rpow,
        Real.norm_of_nonneg hc]
      simp

#print axioms sign_unit
#print axioms wrong_order
#print axioms repeated
#print axioms by_multiplicity
#print axioms derive_expansion
#print axioms term_cons
#print axioms full_sum
#print axioms disk_term_eq
#print axioms integral_paths
#print axioms phase_steps
#print axioms remaining_bound
#print axioms split_error
#print axioms walk_error
#print axioms cone_bound
#print axioms coefficient_bound
#print axioms shift_order
#print axioms uniform_directional
#print axioms angular_norm
end Helmholtz.Instability.Patch
end
