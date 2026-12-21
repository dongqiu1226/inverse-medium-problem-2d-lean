import Mathlib
import Helmholtz.Signs
import Helmholtz.InstabilityVisits

/-!
# High-frequency instability and the concentration construction

Line references are to the source/main.tex snapshot with SHA-256 prefix cfca6635.
No propagation or geodesic ray transform result is asserted here. The inputs of each
conditional result specify what is still required from the analysis.
-/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate

namespace Helmholtz.Instability

/-! ## Background medium (2183–2231) -/

/-- Sum of the off-diagonal decay factors to the left of patch n. -/
theorem dyadic_row (n : ℕ) :
    (∑ i ∈ Finset.range n, (1/8 : ℝ) ^ (n-i)) ≤ 1/7 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (∑ i ∈ Finset.range n, (1/8 : ℝ) ^ (n+1-i)) =
        (∑ i ∈ Finset.range n, (1/8 : ℝ) ^ (n-i)) * (1/8) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, pow_succ]
    rw [h, show n+1-n = 1 by omega, pow_one]
    linarith

/-- Lines 2192–2199. The Fourier estimate is the hypothesis on the Gram matrix.
The conclusion is the exact inverse-P bound before taking square roots. -/
theorem dyadic_average {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) {C : ℝ} (hC : 0 ≤ C) (P : ℕ) (hP : 0 < P)
    (gram : ∀ i j : ℕ, i ≤ j → j < P →
      |inner ℝ (u i) (u j)| ≤ C * (1/8 : ℝ) ^ (j-i)) :
    ‖(P : ℝ)⁻¹ • (∑ i ∈ Finset.range P, u i)‖ ^ 2 ≤ (9/7) * C / P := by
  have bound : ∀ n : ℕ, n ≤ P →
      ‖∑ i ∈ Finset.range n, u i‖ ^ 2 ≤ (9/7) * C * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hdiag := (le_abs_self _).trans (gram n n le_rfl hn)
      rw [real_inner_self_eq_norm_sq, Nat.sub_self, pow_zero, mul_one] at hdiag
      have hcross : inner ℝ (∑ i ∈ Finset.range n, u i) (u n) ≤ C * (1/7) := by
        rw [sum_inner]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (dyadic_row n) hC)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi =>
          (le_abs_self _).trans (gram i n (Finset.mem_range.mp hi).le hn)
      rw [Finset.sum_range_succ, norm_add_sq_real, Nat.cast_succ]
      linarith [ih (by omega)]
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), mul_pow]
  refine (mul_le_mul_of_nonneg_left (bound P le_rfl) (sq_nonneg _)).trans_eq ?_
  field_simp <;> ring

/-- Lines 2227–2231. A concrete choice of the positive off-axis lower bound. -/
theorem off_axis {δ ξ η n : ℝ} (hδ : 0 < δ) (hs : δ < 1/8)
    (hn : 1-δ/2 ≤ n) (hξ : |ξ| ≤ 1-δ) (hp : ξ^2 + η^2 = n) :
    Real.sqrt δ ≤ |η| := by
  have hsq : ξ^2 ≤ (1-δ)^2 := by
    have h := abs_le.mp hξ
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
  have hη : δ ≤ η^2 := by nlinarith
  simpa only [Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt hη)

/-- Lines 2351–2362. The bound on |a μ| absorbs the shift uniformly in a. -/
theorem divisor_bound {a μ η c : ℝ} (hη : c/2 ≤ |η|) (ha : |a*μ| ≤ c/2) :
    |a| * (c/2) ≤ |2*a*η + a^2*μ| := by
  have h := abs_add_le (2*η + a*μ) (-(a*μ))
  rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [show 2*a*η + a^2*μ = a * (2*η + a*μ) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)

/-- Lines 2373–2376. A chain of unit shifts and even-order factors cannot
produce the unshifted mode at odd order. -/
inductive Mode : ℕ → ℤ → Prop
  | start : Mode 0 0
  | up {j : ℕ} {a : ℤ} : Mode j a → Mode (j+1) (a+1)
  | down {j : ℕ} {a : ℤ} : Mode j a → Mode (j+1) (a-1)
  | evenStep {j : ℕ} {a : ℤ} (l : ℕ) : Mode j a → Mode (j+2*l) a

theorem mode_parity {j : ℕ} {a : ℤ} (h : Mode j a) :
    - (j : ℤ) ≤ a ∧ a ≤ (j : ℤ) ∧ a % 2 = (j : ℤ) % 2 := by
  induction h <;> omega

theorem odd_mode_nonzero {j : ℕ} {a : ℤ} (h : Mode j a) (hj : j % 2 = 1) : a ≠ 0 := by
  have := mode_parity h
  omega

/-! ## Half turns, telescope and cancellation (2390–2484) -/

/-- Lines 2399–2404, on one spherical harmonic with the specified eigenvalue.
The eigenvalue and antipodal parity themselves remain geometric inputs. -/
theorem spectral_phase (l : ℕ) :
    Complex.exp (-(Real.pi * Complex.I) * ((l : ℂ) + 1/2)) =
      -Complex.I * (-1 : ℂ)^l := by
  rw [show -(Real.pi * Complex.I) * ((l : ℂ) + 1/2) =
        -((Real.pi : ℂ) / 2 * Complex.I) + l * -(Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg_pi_mul_I,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Both orientations of (2477), using integer exponents. -/
theorem transition_phase (c : ℂ) (hc : c ≠ 0) (i : ℕ → ℤ) (d : ℕ) :
    c ^ (i 0 - i d) * (∏ j ∈ Finset.range d, c ^ (i (j+1) - i j)) = 1 := by
  have aux : ∀ n : ℕ, (∏ j ∈ Finset.range n, c ^ (i (j+1) - i j)) =
      c ^ (i n - i 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ← zpow_add₀ hc]
      congr 1
      omega
  rw [aux, ← zpow_add₀ hc, show i 0 - i d + (i d - i 0) = 0 by omega, zpow_zero]

open Helmholtz2D.Signs

/-- The common contribution can be vector- or operator-valued. -/
theorem pull_zsmul {E : Type*} [AddCommGroup E] (w : E) (xs : List ℤ) :
    (xs.map (fun z => z • w)).sum = xs.sum • w := by
  induction xs with
  | nil => simp
  | cons z xs ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, add_smul]

/-- Lines 2472–2482. For each multiplicity list the common field is independent
of the actual indices. A separate remainder may depend on every index tuple. -/
theorem ordered_remainder {E : Type*} [AddCommGroup E] (r : ℕ) (ms : List ℕ)
    (positive : ∀ m ∈ ms, 0 < m) (odd : ms.sum % 2 = 1) (bound : ms.sum < 2*r)
    (w : E) (err : List ℕ → E) :
    ((tuples 0 (2^r) ms.length).map (fun js =>
      monomial (fun j => (word r)[j]?.getD 0) ms js • w + err js)).sum =
      ((tuples 0 (2^r) ms.length).map err).sum := by
  let σ := fun j : Nat => (word r)[j]?.getD 0
  have split : ∀ xs : List (List ℕ),
      (xs.map (fun js => monomial σ ms js • w + err js)).sum =
      (xs.map (monomial σ ms)).sum • w + (xs.map err).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_smul]
      abel
  have hz : ((tuples 0 (2^r) ms.length).map (monomial σ ms)).sum = 0 :=
    signs r ms positive odd bound
  rw [split, hz, zero_smul, zero_add]


/-! ## Precise analytic targets and reductions -/

/-- Lemma 6.2, lines 2298–2304. S N k b is the scattering operator,
and ι embeds the Hilbert–Schmidt class H in the operator algebra A.
The derivative identity includes membership in the HS class.
The analytic construction of these maps is an open input. -/
def OddVariationsGoal {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup H] (R : ℕ) (S : ℝ → ℝ → ℝ → A) (ι : H → A) : Prop :=
  ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a → ∃ C N₀ : ℝ, 0 < C ∧ 1 ≤ N₀ ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^J), ∀ d : ℕ, 1 ≤ d → d < 2*R → d % 2 = 1 →
      ∃ v : H, ι v = iteratedDeriv d (S N k) 0 ∧ ‖v‖ ≤ C * N^(-a)

/-- One entry of the actual ordered sum for a labelled list of visits. -/
def signedTerm {H : Type*} [AddCommGroup H] (R : ℕ) (ms js : List ℕ) (w : H) : H :=
  monomial (fun j => (word R)[j]?.getD 0) ms js • w

/-- A separate error bound for every tuple. -/
theorem list_sum_bound {U H : Type*} [NormedAddCommGroup H]
    (xs : List U) (f : U → H) (c : ℝ) (h : ∀ j ∈ xs, ‖f j‖ ≤ c) :
    ‖(xs.map f).sum‖ ≤ (xs.length : ℝ) * c := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h₁ := h j (by simp)
    have h₂ := ih (fun i hi => h i (by simp [hi]))
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- All positive compositions of d must be present. The field W records
the actual contributions after the two orientations are collected, and
V is the common leading amplitude for a fixed multiplicity pattern. -/
def OrderedControl {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : ℕ) (S : ℝ → ℝ → ℝ → A) (ι : H →L[ℝ] A)
    (types : ℕ → Finset (List ℕ))
    (W : ℝ → ℝ → ℕ → List ℕ → List ℕ → H) (V : ℝ → ℝ → ℕ → List ℕ → H) : Prop :=
  (∀ d ms, ms ∈ types d ↔ (∀ m ∈ ms, 0 < m) ∧ ms.sum = d) ∧
  ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a → ∃ C N₀ : ℝ, 0 < C ∧ 1 ≤ N₀ ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^J), ∀ d : ℕ, 1 ≤ d → d < 2*R → d % 2 = 1 →
      ι (∑ ms ∈ types d, ((tuples 0 (2^R) ms.length).map (W N k d ms)).sum) =
        iteratedDeriv d (S N k) 0 ∧
      ∀ ms ∈ types d, ∀ js ∈ tuples 0 (2^R) ms.length,
        ‖W N k d ms js - signedTerm R ms js (V N k d ms)‖ ≤ C * N^(-a)

/-- Lines 2479–2484. The input is a fixed family of ordered contributions,
with a separate bound for every tuple. The output constant includes the
number of tuples and is uniform in d. The microlocal reduction to W, V
is not proved here. -/
theorem odd_from_grouping {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {R : ℕ} {S : ℝ → ℝ → ℝ → A} {ι : H →L[ℝ] A}
    {types : ℕ → Finset (List ℕ)}
    {W : ℝ → ℝ → ℕ → List ℕ → List ℕ → H} {V : ℝ → ℝ → ℕ → List ℕ → H}
    (grouped : OrderedControl R S ι types W V) :
    OddVariationsGoal R S ι := by
  intro J hJ a ha
  obtain ⟨C, N₀, hC, hN₀, h⟩ := grouped.2 J hJ a ha
  let count := fun d => ∑ ms ∈ types d, ((tuples 0 (2^R) ms.length).length : ℝ)
  have hcount : ∀ d : ℕ, 0 ≤ count d := fun _ => Finset.sum_nonneg fun _ _ => by positivity
  let M := ∑ d ∈ Finset.range (2*R), count d
  have hM : 0 ≤ M := Finset.sum_nonneg fun d _ => hcount d
  refine ⟨(M+1)*C, N₀, by positivity, hN₀, ?_⟩
  intro N hN k hk d hd hd' ho
  have hp : 0 < N := zero_lt_one.trans_le (hN₀.trans hN)
  obtain ⟨he, hterm⟩ := h N hN k hk d hd hd' ho
  have hdM : count d ≤ M :=
    Finset.single_le_sum (f := count) (fun i _ => hcount i) (Finset.mem_range.mpr hd')
  refine ⟨_, he, ?_⟩
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ ms ∈ types d, ((tuples 0 (2^R) ms.length).length : ℝ) * (C*N^(-a)) := by
      apply Finset.sum_le_sum
      intro ms hms
      obtain ⟨hpos, hsum⟩ := (grouped.1 d ms).mp hms
      let err := fun js => W N k d ms js - signedTerm R ms js (V N k d ms)
      have hzero := ordered_remainder R ms hpos (by omega) (by omega) (V N k d ms) err
      have heq : (fun js => signedTerm R ms js (V N k d ms) + err js) = W N k d ms := by
        funext js
        unfold err
        abel
      unfold signedTerm at heq
      rw [heq] at hzero
      rw [hzero]
      exact list_sum_bound _ err _ (hterm ms hms)
    _ = count d * (C*N^(-a)) := by rw [← Finset.sum_mul] <;> rfl
    _ ≤ (M+1) * (C*N^(-a)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- Raw contributions, prior to collecting multiplicities. A true entry
uses the reverse orientation. The only approximation is a single-path
one, with a separate remainder even on wrongly oriented paths. -/
def VisitExpansion {H : Type*} [AddCommGroup H] (R d : ℕ) (rev : Bool)
    (W E V : List ℕ → H) : Prop :=
  (∀ xs ms js, Visits.Valid (2^R) xs ms js → xs.length = d →
    W (Visits.orient rev xs) =
      (((Visits.orient rev xs).map (fun j => (word R)[j]?.getD 0)).prod) •
        V (Visits.orient rev ms) + E (Visits.orient rev xs)) ∧
  (∀ xs : List ℕ, xs.length = d → (∀ i ∈ xs, i < 2^R) →
    ¬xs.Pairwise (fun i j => if rev then i ≥ j else i ≤ j) → W xs = E xs)

/-- Both orientations are estimated in precisely the same norm. The
factor (2^R)^d is from counting all visits, with no asymptotic notation. -/
theorem single_path_bound {H : Type*} [NormedAddCommGroup H] {R d : ℕ}
    {rev : Bool} {W E V : List ℕ → H} {c : ℝ} (ho : d % 2 = 1) (hd : d < 2*R)
    (h : VisitExpansion R d rev W E V)
    (hE : ∀ xs ∈ Visits.allVisits (2^R) d, ‖E xs‖ ≤ c) :
    ‖((Visits.allVisits (2^R) d).map W).sum‖ ≤ (↑((2^R)^d : ℕ) : ℝ) * c := by
  have hz := Visits.cancel_all_visits (E := H) zero_add add_assoc add_comm R d ho hd rev W E
    (fun ms (z : ℤ) => z • V ms) (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)
    h.1 h.2
  rw [hz]
  simpa only [Visits.count_allVisits] using list_sum_bound _ E c hE

/-- Lemma 6.2 conditional on the ungrouped, two-direction propagation
estimates at each individual path. In contrast with OrderedControl,
there is no input enumerator of compositions or grouped operator sum.
ContDiffAt explicitly supplies existence of the derivatives used here.
All prefactors in the scattering derivative belong to W and E. -/
theorem odd_from_visits {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {R : ℕ} {S : ℝ → ℝ → ℝ → A} {ι : H →L[ℝ] A}
    (input : ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a → ∃ C N₀ : ℝ, 0 < C ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^J), ∀ d : ℕ, 1 ≤ d → d < 2*R → d % 2 = 1 →
        ContDiffAt ℝ d (S N k) 0 ∧ ∃ W E V : Bool → List ℕ → H,
          ι (((Visits.allVisits (2^R) d).map (W false)).sum +
              ((Visits.allVisits (2^R) d).map (W true)).sum) = iteratedDeriv d (S N k) 0 ∧
          ∀ rev : Bool, VisitExpansion R d rev (W rev) (E rev) (V rev) ∧
            ∀ xs ∈ Visits.allVisits (2^R) d, ‖E rev xs‖ ≤ C * N^(-a)) :
    OddVariationsGoal R S ι := by
  intro J hJ a ha
  obtain ⟨C, N₀, hC, hN₀, hi⟩ := input J hJ a ha
  let M := (2^R : ℕ)^(2*R)
  have hM : 0 < (M : ℝ) := by unfold M; positivity
  refine ⟨2 * (M : ℝ) * C, N₀, by positivity, hN₀, ?_⟩
  intro N hN k hk d hd hd' ho
  have hp : 0 < N := zero_lt_one.trans_le (hN₀.trans hN)
  obtain ⟨_, W, E, V, hw, hs⟩ := hi N hN k hk d hd hd' ho
  have hcount : (↑((2^R)^d : ℕ) : ℝ) ≤ M := by
    exact_mod_cast (show (2^R : ℕ)^d ≤ M from
      Nat.pow_le_pow_right (by positivity) hd'.le)
  have he (rev : Bool) : ‖((Visits.allVisits (2^R) d).map (W rev)).sum‖ ≤
      (M:ℝ) * (C * N^(-a)) :=
    (single_path_bound ho hd' (hs rev).1 (hs rev).2).trans
      (mul_le_mul_of_nonneg_right hcount (by positivity))
  refine ⟨_, hw, ?_⟩
  exact (norm_add_le _ _).trans ((add_le_add (he false) (he true)).trans_eq (by ring))

/-- Lemma 6.3, lines 2511–2517. B N k b is the HS-valued generator.
The exponent L and both constants are chosen before N, k and b.
There is no upper bound on k and no J dependence. -/
def GeneratorGrowthGoal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (kMin : ℝ) (B : ℝ → ℝ → ℝ → H) : Prop :=
  ∀ m : ℕ, ∃ (L : ℕ) (C N₀ : ℝ), 0 < C ∧ 1 ≤ N₀ ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ k : ℝ, max 1 kMin ≤ k → ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      ‖iteratedDeriv m (B N k) b‖ ≤ C * k^(3/2 : ℝ) * N^L

#print axioms dyadic_row
#print axioms dyadic_average
#print axioms off_axis
#print axioms divisor_bound
#print axioms mode_parity
#print axioms odd_mode_nonzero
#print axioms spectral_phase
#print axioms transition_phase
#print axioms pull_zsmul
#print axioms ordered_remainder
#print axioms list_sum_bound
#print axioms odd_from_grouping
#print axioms single_path_bound
#print axioms odd_from_visits

end Helmholtz.Instability

end
