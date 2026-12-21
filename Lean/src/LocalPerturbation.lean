import BornVisits

/-!
# Local construction from a single outgoing problem

Class C, Lemmas 6.2 and 6.3, lines 2281–2312, 2490–2517.
V is intended to be the (realified) Hilbert–Schmidt space of local
fields. X is the real vector space of outgoing fields on which the
free differential expression P and restriction r are defined.
There is no boundedness requirement on P and no norm on X.

The only analytic input for the local inverse is an outgoing solution
for each right-hand side at one center b, uniqueness there and a
bounded local restriction G. In particular, the construction at b=0
does not assert any frequency-uniform Neumann radius. At a general
admissible b the construction starts anew with the inverse at b.
-/

noncomputable section
open Set
namespace Helmholtz.Instability.FirstBorn.Local

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [AddCommGroup X] [Module ℝ X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The order is G Q throughout. -/
def step (b : ℝ) (G Q : Op V) (t : ℝ) : Op V := (t-b) • G.comp Q

def window (b : ℝ) (G Q : Op V) : Set ℝ :=
  {t | |t-b| * ‖G.comp Q‖ < 1}

theorem window_open (b : ℝ) (G Q : Op V) : IsOpen (window b G Q) := by
  unfold window
  exact isOpen_lt (by fun_prop) continuous_const

theorem center_mem (b : ℝ) (G Q : Op V) : b ∈ window b G Q := by
  simp [window]

theorem step_small {b t : ℝ} {G Q : Op V} (ht : t ∈ window b G Q) :
    ‖step b G Q t‖ < 1 := by
  rw [step, norm_smul, Real.norm_eq_abs]
  exact ht

def residual (b : ℝ) (G Q : Op V) (t : ℝ) : Op V := 1 - step b G Q t

theorem residual_injective {b t : ℝ} {G Q : Op V} (ht : t ∈ window b G Q) :
    Function.Injective (residual b G Q t) := by
  intro v w he
  have hz : residual b G Q t (v-w) = 0 := by rw [map_sub, he, sub_self]
  change (v-w) - step b G Q t (v-w) = 0 at hz
  by_contra hne
  have hpos : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : ‖step b G Q t (v-w)‖ < ‖v-w‖ := by
    refine ((step b G Q t).le_opNorm _).trans_lt ?_
    simpa only [one_mul] using mul_lt_mul_of_pos_right (step_small ht) hpos
  exact (ne_of_lt hlt) (congrArg norm (sub_eq_zero.mp hz).symm)

/-- This sum is used only on the strict contraction window. -/
def series (T : Op V) : Op V := ∑' n : ℕ, T^n

def localG (b : ℝ) (G Q : Op V) (t : ℝ) : Op V :=
  (series (step b G Q t)).comp G

variable [CompleteSpace V]

theorem series_unfold {T : Op V} (hT : ‖T‖ < 1) :
    series T = 1 + T * series T := by
  have hs : Summable (fun n : ℕ => T^n) := summable_geometric_of_norm_lt_one hT
  have htail : HasSum (fun n : ℕ => T^(n+1)) (T * series T) := by
    simpa only [pow_succ', series] using hs.hasSum.mul_left T
  have h := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, htail.tsum_eq] at h
  exact h.symm

theorem solve_local {b t : ℝ} {G Q : Op V} (ht : t ∈ window b G Q) (x : V) :
    localG b G Q t x = G x + (t-b) • G (Q (localG b G Q t x)) := by
  exact congrArg (fun T : Op V => T (G x)) (series_unfold (step_small ht))

theorem solve_local_source {b t : ℝ} {G Q : Op V} (ht : t ∈ window b G Q) (x : V) :
    localG b G Q t x = G (x + (t-b) • Q (localG b G Q t x)) := by
  rw [map_add, map_smul]
  exact solve_local ht x

theorem local_at_center (b : ℝ) (G Q : Op V) : localG b G Q b = G := by
  ext x
  simpa using solve_local (center_mem b G Q) x

theorem residual_solve {b t : ℝ} {G Q : Op V} (ht : t ∈ window b G Q) (x : V) :
    residual b G Q t (localG b G Q t x) = G x := by
  change localG b G Q t x - (t-b) • G (Q (localG b G Q t x)) = G x
  exact sub_eq_iff_eq_add.mpr (solve_local ht x)

theorem change_center (b : ℝ) (G Q : Op V) (t u : ℝ) (v : V) :
    residual b G Q t v = residual b G Q u v + (u-t) • G (Q v) := by
  change v - (t-b) • G (Q v) = v - (u-b) • G (Q v) + (u-t) • G (Q v)
  rw [show u-t = (u-b) - (t-b) by ring, sub_smul (u-b) (t-b)]
  abel

/-- The two-point resolvent identity is a consequence of the construction.
No derivative bounds or inverse at another parameter occur as inputs. -/
theorem local_resolvent (b : ℝ) (G Q : Op V) :
    ∀ t ∈ window b G Q, ∀ u ∈ window b G Q, ∀ x,
      localG b G Q u x - localG b G Q t x =
      (u-t) • localG b G Q t (Q (localG b G Q u x)) := by
  intro t ht u hu x
  apply residual_injective ht
  rw [map_sub, map_smul, residual_solve ht x,
    residual_solve ht (Q (localG b G Q u x)),
    change_center b G Q t u (localG b G Q u x), residual_solve hu x]
  abel

/-- An explicit inverse bound with the distance to the contraction
threshold. Only the estimate at the center is used in the jet bounds. -/
theorem local_bound {b t ε : ℝ} {G Q : Op V}
    (he : ε < 1) (ht : |t-b| * ‖G.comp Q‖ ≤ ε) :
    ‖localG b G Q t‖ ≤ ‖G‖ / (1-ε) := by
  have hwin : t ∈ window b G Q := ht.trans_lt he
  have hpos := sub_pos.mpr he
  apply (localG b G Q t).opNorm_le_bound (div_nonneg (norm_nonneg _) hpos.le)
  intro x
  let v := localG b G Q t x
  have hdiff : v - G x = step b G Q t v := by
    change v - G x = (t-b) • G (Q v)
    rw [sub_eq_iff_eq_add]
    exact (solve_local hwin x).trans (add_comm _ _)
  have hstep : ‖step b G Q t‖ ≤ ε := by
    rw [step, norm_smul, Real.norm_eq_abs]
    exact ht
  have hnorm : ‖v - G x‖ ≤ ε * ‖v‖ := by
    rw [hdiff]
    exact ((step b G Q t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
  change ‖v‖ ≤ ‖G‖ / (1-ε) * ‖x‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith [norm_sub_norm_le v (G x), G.le_opNorm x]

/-! ## Passing between the outgoing differential problem and the local inverse -/

theorem contrast_shift (M Q : Op V) (b t : ℝ) (v : V) :
    (M + t • Q) v = (M + b • Q) v + (t-b) • Q v := by
  change M v + t • Q v = M v + b • Q v + (t-b) • Q v
  rw [sub_smul]
  abel

theorem identify_solution (P r : X →ₗ[ℝ] V) (B : Op V) (z : V → X)
    (hz : ∀ x, P (z x) = x + B (r (z x)))
    (hu : ∀ w, P w = B (r w) → w = 0)
    (x : V) (w : X) (hw : P w = x + B (r w)) : w = z x := by
  apply sub_eq_zero.mp
  apply hu
  rw [map_sub, map_sub, map_sub, hw, hz]
  abel

/-- Outgoing solution throughout space. Only z at the center b is used. -/
def solution (z : V → X) (b : ℝ) (G Q : Op V) (t : ℝ) (x : V) : X :=
  z (x + (t-b) • Q (localG b G Q t x))

theorem restriction (r : X →ₗ[ℝ] V) (z : V → X) {b t : ℝ} {G Q : Op V}
    (hr : ∀ x, r (z x) = G x) (ht : t ∈ window b G Q) (x : V) :
    r (solution z b G Q t x) = localG b G Q t x := by
  rw [solution, hr]
  exact (solve_local_source ht x).symm

theorem solution_equation (P r : X →ₗ[ℝ] V) (M : Op V) (z : V → X)
    {b t : ℝ} {G Q : Op V}
    (hz : ∀ x, P (z x) = x + (M + b • Q) (r (z x)))
    (hr : ∀ x, r (z x) = G x) (ht : t ∈ window b G Q) (x : V) :
    P (solution z b G Q t x) = x + (M + t • Q) (r (solution z b G Q t x)) := by
  have he : P (solution z b G Q t x) =
      (x + (t-b) • Q (localG b G Q t x)) +
        (M + b • Q) (r (solution z b G Q t x)) :=
    hz (x + (t-b) • Q (localG b G Q t x))
  rw [he, contrast_shift M Q b t, restriction r z hr ht]
  abel

theorem solution_unique (P r : X →ₗ[ℝ] V) (M : Op V) (z : V → X)
    {b t : ℝ} {G Q : Op V}
    (hz : ∀ x, P (z x) = x + (M + b • Q) (r (z x)))
    (hu : ∀ w, P w = (M + b • Q) (r w) → w = 0)
    (hr : ∀ x, r (z x) = G x) (ht : t ∈ window b G Q) (x : V) (w : X)
    (hw : P w = x + (M + t • Q) (r w)) :
    w = solution z b G Q t x := by
  have he : w = z (x + (t-b) • Q (r w)) := by
    apply identify_solution P r (M + b • Q) z hz hu
    rw [hw, contrast_shift M Q b t]
    abel
  have hv : r w = G (x + (t-b) • Q (r w)) :=
    (congrArg r he).trans (hr _)
  rw [map_add, map_smul] at hv
  have hloc : r w = localG b G Q t x := by
    apply residual_injective ht
    rw [residual_solve ht x]
    change r w - (t-b) • G (Q (r w)) = G x
    exact sub_eq_iff_eq_add.mpr hv
  rw [hloc] at he
  exact he

theorem well_posed_near (P r : X →ₗ[ℝ] V) (M : Op V) (z : V → X)
    {b : ℝ} {G Q : Op V}
    (hz : ∀ x, P (z x) = x + (M + b • Q) (r (z x)))
    (hu : ∀ w, P w = (M + b • Q) (r w) → w = 0)
    (hr : ∀ x, r (z x) = G x) :
    ∀ t ∈ window b G Q, ∀ x : V, ∃! w : X, P w = x + (M + t • Q) (r w) := by
  intro t ht x
  exact ⟨solution z b G Q t x, solution_equation P r M z hz hr ht x,
    fun w hw => solution_unique P r M z hz hu hr ht x w hw⟩

/-- This uses free outgoing uniqueness on X. No inverse of the spatial
restriction, and no trace of an arbitrary L² function, is used. -/
theorem free_recovery (P : X →ₗ[ℝ] V) (free : V → X)
    (hf : ∀ x, P (free x) = x) (hu : ∀ w, P w = 0 → w = 0) (w : X) :
    w = free (P w) := by
  apply sub_eq_zero.mp
  apply hu
  rw [map_sub, hf, sub_self]

/-- The free-composition identity needed by GeneratorScales.Spatial. -/
theorem free_identity (P r : X →ₗ[ℝ] V) (M F : Op V) (z free : V → X)
    {b : ℝ} {G Q : Op V}
    (hz : ∀ x, P (z x) = x + (M + b • Q) (r (z x)))
    (hr : ∀ x, r (z x) = G x) (hf : ∀ x, P (free x) = x)
    (hu : ∀ w, P w = 0 → w = 0) (hF : ∀ x, r (free x) = F x) :
    ∀ t ∈ window b G Q, ∀ x : V,
      localG b G Q t x = F (x + (M + t • Q) (localG b G Q t x)) := by
  intro t ht x
  have h := congrArg r (free_recovery P free hf hu (solution z b G Q t x))
  rw [hF, solution_equation P r M z hz hr ht x, restriction r z hr ht x] at h
  exact h

/-- The scattered solution for incident columns I. -/
def scattered (z : V → X) (b : ℝ) (G M Q : Op V) (I : V) (t : ℝ) : X :=
  solution z b G Q t ((M + t • Q) I)

theorem scattered_equation (P r : X →ₗ[ℝ] V) (M : Op V) (z : V → X)
    {b t : ℝ} {G Q : Op V}
    (hz : ∀ x, P (z x) = x + (M + b • Q) (r (z x)))
    (hr : ∀ x, r (z x) = G x) (ht : t ∈ window b G Q) (I : V) :
    P (scattered z b G M Q I t) =
      (M + t • Q) (I + r (scattered z b G M Q I t)) := by
  rw [map_add (M + t • Q)]
  exact solution_equation P r M z hz hr ht _

theorem total_restriction (r : X →ₗ[ℝ] V) (M : Op V) (z : V → X)
    {b t : ℝ} {G Q : Op V} (hr : ∀ x, r (z x) = G x)
    (ht : t ∈ window b G Q) (I : V) :
    I + r (scattered z b G M Q I t) = Original.total (localG b G Q) Q M I t := by
  rw [scattered, restriction r z hr ht] <;> rfl

/-- The normalized far-field observation need only be given for one
outgoing solution at the chosen t. It is identified with the source
of the canonical solution using the two uniqueness statements. -/
theorem observed_source (P r : X →ₗ[ℝ] V) (M : Op V) (z free : V → X)
    {b t : ℝ} {G Q : Op V}
    (hz : ∀ x, P (z x) = x + (M + b • Q) (r (z x)))
    (hu : ∀ w, P w = (M + b • Q) (r w) → w = 0)
    (hr : ∀ x, r (z x) = G x)
    (hf : ∀ x, P (free x) = x) (hf₀ : ∀ w, P w = 0 → w = 0)
    (ht : t ∈ window b G Q) (I : V) (read : X → H)
    (Y : V →L[ℝ] H) (hY : ∀ x, read (free x) = Y x)
    (ι : H →L[ℝ] A) (S Sfree : A)
    (obs : ∃ w : X, P w = (M + t • Q) (I + r w) ∧ S = Sfree + ι (read w)) :
    S = Sfree + (ι.comp Y)
      ((M + t • Q) (Original.total (localG b G Q) Q M I t)) := by
  obtain ⟨w,hw,hs⟩ := obs
  have he : w = scattered z b G M Q I t := by
    unfold scattered
    apply solution_unique P r M z hz hu hr ht
    rw [hw, map_add]
  have hread : read w = Y (P w) := (congrArg read (free_recovery P free hf hf₀ w)).trans (hY _)
  rw [hs, hread, hw, he, total_restriction r M z hr ht] <;> rfl

/-- The field equations imply the complete path derivative formula
without presupposing a family of local inverses. The physical parameter
neighborhood and the contraction neighborhood may both depend on N,k. -/
theorem derivative_from_outgoing (R : ℕ) (patch : ℕ → Op V)
    (P r : X →ₗ[ℝ] V) (M G : Op V) (z free : V → X)
    (hz : ∀ x, P (z x) = x + M (r (z x)))
    (hu : ∀ w, P w = M (r w) → w = 0)
    (hr : ∀ x, r (z x) = G x)
    (hf : ∀ x, P (free x) = x) (hf₀ : ∀ w, P w = 0 → w = 0)
    (I : V) (read : X → H)
    (Y : V →L[ℝ] H) (hY : ∀ x, read (free x) = Y x)
    (ι : H →L[ℝ] A) (S : ℝ → A) (Sfree : A)
    {O : Set ℝ} (hO : IsOpen O) (h₀ : (0 : ℝ) ∈ O)
    (obs : ∀ t ∈ O, ∃ w : X, P w = (M + t • contrast R patch) (I + r w) ∧
      S t = Sfree + ι (read w)) (d : ℕ) :
    ι (((paths (2^R) (d+1)).map (fun js =>
      weight R js • pathValue G M I Y patch (d+1) js)).sum) =
        iteratedDeriv (d+1) S 0 := by
  let Q := contrast R patch
  have ho := (window_open 0 G Q).inter hO
  have hmem : (0:ℝ) ∈ window 0 G Q ∩ O := ⟨center_mem 0 G Q, h₀⟩
  have h := derivative_as_paths R patch (localG 0 G Q) M I Y ι S Sfree ho hmem
    (fun t ht u hu' => local_resolvent 0 G Q t ht.1 u hu'.1)
    (fun t ht => observed_source P r M z free (b := 0) (G := G) (Q := Q)
      (by simpa only [zero_smul, add_zero] using hz)
      (by simpa only [zero_smul, add_zero] using hu)
      hr hf hf₀ ht.1 I read Y hY ι (S t) Sfree (obs t ht.2)) d
  rw [local_at_center] at h
  exact h

/-- Lines 2298–2304 and 2466–2484. The open propagation input now uses
only the unperturbed inverse G. The same data determine the actual
path value, the local inverse, the observed family and every derivative.
The conclusion still requires the unsigned single-path analysis. -/
theorem odd_from_outgoing {R : ℕ} {S : ℝ → ℝ → ℝ → A} (ι : H →L[ℝ] A)
    (input : ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a → ∃ C N₀ : ℝ, 0 < C ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^J),
      ∃ (O : Set ℝ) (patch : ℕ → Op V) (P r : X →ₗ[ℝ] V)
        (M G : Op V) (z free : V → X) (I : V) (read : X → H)
        (Y : V →L[ℝ] H) (Sfree : A),
        IsOpen O ∧ (0 : ℝ) ∈ O ∧
        (∀ x, P (z x) = x + M (r (z x))) ∧
        (∀ w, P w = M (r w) → w = 0) ∧ (∀ x, r (z x) = G x) ∧
        (∀ x, P (free x) = x) ∧ (∀ w, P w = 0 → w = 0) ∧
        (∀ x, read (free x) = Y x) ∧
        (∀ t ∈ O, ∃ w : X, P w = (M + t • contrast R patch) (I + r w) ∧
          S N k t = Sfree + ι (read w)) ∧
        ∀ d : ℕ, 1 ≤ d → d < 2*R → d % 2 = 1 →
          ∃ (u₀ : List ℕ → H) (E W : Bool → List ℕ → H), ∀ rev : Bool,
          UnsignedControl R d rev
            (channel (pathValue G M I Y patch d) u₀ rev) (E rev) (W rev) ∧
          ∀ xs ∈ Visits.allVisits (2^R) d, ‖E rev xs‖ ≤ C * N^(-a)) :
    OddVariationsGoal R S ι := by
  refine odd_from_sources (V := V) (R := R) (S := S) ι
    (fun d _ _ _ => paths_perm_visits (2^R) d) ?_
  intro J hJ a ha
  obtain ⟨C,N₀,hC,hN₀,hdata⟩ := input J hJ a ha
  refine ⟨C,N₀,hC,hN₀,?_⟩
  intro N hN k hk
  obtain ⟨O,patch,P,r,M,G,z,free,I,read,Y,Sfree,hO,h₀,hz,hu,hr,hf,hf₀,hY,hobs,hpaths⟩ :=
    hdata N hN k hk
  let Q := contrast R patch
  refine ⟨window 0 G Q ∩ O, patch, localG 0 G Q, M, I, Y, Sfree,
    (window_open 0 G Q).inter hO, ⟨center_mem 0 G Q, h₀⟩, ?_, ?_, ?_⟩
  · exact fun t ht u hu' => local_resolvent 0 G Q t ht.1 u hu'.1
  · intro t ht
    exact observed_source P r M z free (b := 0) (G := G) (Q := Q)
      (by simpa only [zero_smul, add_zero] using hz)
      (by simpa only [zero_smul, add_zero] using hu)
      hr hf hf₀ ht.1 I read Y hY ι (S N k t) Sfree (hobs t ht.2)
  · rw [local_at_center]
    exact hpaths


#print axioms window_open
#print axioms center_mem
#print axioms step_small
#print axioms residual_injective
#print axioms series_unfold
#print axioms solve_local
#print axioms solve_local_source
#print axioms local_at_center
#print axioms residual_solve
#print axioms change_center
#print axioms local_resolvent
#print axioms local_bound
#print axioms contrast_shift
#print axioms identify_solution
#print axioms restriction
#print axioms solution_equation
#print axioms solution_unique
#print axioms well_posed_near
#print axioms free_recovery
#print axioms free_identity
#print axioms scattered_equation
#print axioms total_restriction
#print axioms observed_source
#print axioms derivative_from_outgoing
#print axioms odd_from_outgoing

end Helmholtz.Instability.FirstBorn.Local
end
