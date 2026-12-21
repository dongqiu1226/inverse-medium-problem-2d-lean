import FirstBorn

/-!
# From the volume equation to the ordered visit sum

Class C. Manuscript cfca6635, lines 2281–2312 and 2466–2484.
F is the fixed local free outgoing inverse. D t is the volume operator
1 − F (M + t Q), including its inverse as a continuous linear equivalence.
It may be extended arbitrarily outside the stated neighborhood.
No perturbed outgoing inverse or difference identity is an input.

The independent analytic step `volume_derivative` uses no visit enumerator.
The combinatorial step `visit_coverage` inspects a single recursive layer
of Visits.allVisits and awaits verification against its actual definition.
-/

noncomputable section
open Set
namespace Helmholtz.Instability.FirstBorn
open Original

variable {V H A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {U : Set ℝ}

/-- Solve with a compactly supported right-hand side. -/
def outgoing (F : Op V) (D : ℝ → V ≃L[ℝ] V) (t : ℝ) : Op V :=
  (D t).symm.toContinuousLinearMap.comp F

theorem outgoing_apply (F : Op V) (D : ℝ → V ≃L[ℝ] V) (t : ℝ) (x : V) :
    D t (outgoing F D t x) = F x := by
  change D t ((D t).symm (F x)) = _
  exact (D t).apply_symm_apply _

/-- The order of all factors follows directly from the two volume equations. -/
theorem volume_change (F M Q : Op V) (D : ℝ → V ≃L[ℝ] V)
    (hD : ∀ t ∈ U, ∀ v, D t v = v - F ((M + t • Q) v))
    {t u : ℝ} (ht : t ∈ U) (hu : u ∈ U) (v : V) :
    D t v - D u v = (u-t) • F (Q v) := by
  rw [hD t ht v, hD u hu v]
  change (v - F (M v + t • Q v)) - (v - F (M v + u • Q v)) = _
  rw [map_add, map_add, map_smul, map_smul, sub_smul]
  abel

theorem outgoing_difference (F M Q : Op V) (D : ℝ → V ≃L[ℝ] V)
    (hD : ∀ t ∈ U, ∀ v, D t v = v - F ((M + t • Q) v)) :
    ∀ t ∈ U, ∀ u ∈ U, ∀ x, outgoing F D u x - outgoing F D t x =
      (u-t) • outgoing F D t (Q (outgoing F D u x)) := by
  intro t ht u hu x
  have h := volume_change F M Q D hD ht hu (outgoing F D u x)
  rw [outgoing_apply] at h
  apply (D t).injective
  rw [map_sub, map_smul, outgoing_apply, outgoing_apply]
  exact h

/-- A local auxiliary bound from the background alone. The smallness
condition is not used in the coefficient formula or the odd-decay result. -/
theorem background_absorption (F M Q : Op V) (D : ℝ → V ≃L[ℝ] V)
    (hD : ∀ t ∈ U, ∀ v, D t v = v - F ((M + t • Q) v))
    (h₀ : (0 : ℝ) ∈ U) {t : ℝ} (ht : t ∈ U)
    (hsmall : |t| * ‖outgoing F D 0‖ * ‖Q‖ ≤ 1/2) (x : V) :
    ‖outgoing F D t x‖ ≤ 2 * ‖outgoing F D 0‖ * ‖x‖ := by
  let G := outgoing F D
  have hs : G t x - G 0 x = t • G 0 (Q (G t x)) := by
    simpa only [sub_zero] using outgoing_difference F M Q D hD 0 h₀ t ht x
  have hd : ‖G t x - G 0 x‖ ≤ (1/2) * ‖G t x‖ := by
    rw [hs, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |t| * (‖G 0‖ * (‖Q‖ * ‖G t x‖)) :=
        mul_le_mul_of_nonneg_left (((G 0).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _))) (abs_nonneg t)
      _ = (|t| * ‖G 0‖ * ‖Q‖) * ‖G t x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  change ‖G t x‖ ≤ 2 * ‖G 0‖ * ‖x‖
  linarith [norm_sub_norm_le (G t x) (G 0 x), (G 0).le_opNorm x]

/-- The field used in the far-field integral is uniquely identified
with the one differentiated in OriginalInstability. -/
theorem field_from_volume (F M Q : Op V) (D : ℝ → V ≃L[ℝ] V)
    (hD : ∀ t ∈ U, ∀ v, D t v = v - F ((M + t • Q) v))
    {t : ℝ} (ht : t ∈ U) (I v : V)
    (hv : v = I + F ((M + t • Q) v)) :
    v = total (outgoing F D) Q M I t := by
  have hi : D t v = I := by
    rw [hD t ht v]
    exact sub_eq_iff_eq_add.mpr hv
  apply (D t).injective
  rw [hi, total, map_add, outgoing_apply, hD t ht I]
  change I = (I - F ((M + t • Q) I)) + F ((M + t • Q) I)
  exact (sub_add_cancel _ _).symm

/-- The witness v at each t can be chosen separately. No regularity
of a chosen family of witnesses is required. -/
theorem source_from_volume (F M Q : Op V) (D : ℝ → V ≃L[ℝ] V)
    (I : V) (Y : V →L[ℝ] H) (ι : H →L[ℝ] A) (S : ℝ → A) (Sfree : A)
    (hD : ∀ t ∈ U, ∀ v, D t v = v - F ((M + t • Q) v))
    (field : ∀ t ∈ U, ∃ v : V, v = I + F ((M + t • Q) v) ∧
      S t - Sfree = ι (Y ((M + t • Q) v))) :
    ∀ t ∈ U, S t = Sfree +
      (ι.comp Y) ((M + t • Q) (total (outgoing F D) Q M I t)) := by
  intro t ht
  obtain ⟨v,hv,hs⟩ := field t ht
  rw [← field_from_volume F M Q D hD ht I v hv]
  change S t = Sfree + ι (Y ((M + t • Q) v))
  rw [← hs]
  abel

/-- Lines 2286–2312. All integer derivative orders d+1, including even
ones, without any growth or convergence restriction on the frequency. -/
theorem volume_derivative (R : ℕ) (P : ℕ → Op V) (F M : Op V)
    (D : ℝ → V ≃L[ℝ] V) (I : V)
    (Y : V →L[ℝ] H) (ι : H →L[ℝ] A) (S : ℝ → A) (Sfree : A)
    (hU : IsOpen U) (h₀ : (0 : ℝ) ∈ U)
    (hD : ∀ t ∈ U, ∀ v, D t v = v - F ((M + t • contrast R P) v))
    (field : ∀ t ∈ U, ∃ v : V, v = I + F ((M + t • contrast R P) v) ∧
      S t - Sfree = ι (Y ((M + t • contrast R P) v))) (d : ℕ) :
    ι (((paths (2^R) (d+1)).map (fun js =>
      weight R js • pathValue (outgoing F D 0) M I Y P (d+1) js)).sum) =
      iteratedDeriv (d+1) S 0 :=
  derivative_as_paths R P (outgoing F D) M I Y ι S Sfree hU h₀
    (outgoing_difference F M (contrast R P) D hD)
    (source_from_volume F M (contrast R P) D I Y ι S Sfree hD field) d

theorem distinct_append {X : Type*} {l r : List X}
    (hl : l.Nodup) (hr : r.Nodup) (h : ∀ x ∈ l, x ∉ r) : (l ++ r).Nodup := by
  induction l with
  | nil => simpa using hr
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hl
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxs (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))⟩
    intro hm
    exact (List.mem_append.mp hm).elim hx (h x (by simp))

theorem distinct_head (i : ℕ) {tails : List (List ℕ)} (h : tails.Nodup) :
    (tails.map (List.cons i)).Nodup := by
  induction tails with
  | nil => simp
  | cons js tails ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro he
    obtain ⟨ys,hy,hys⟩ := List.mem_map.mp he
    have heq : ys = js := (List.cons.inj hys).2
    exact hj (heq ▸ hy)

theorem distinct_extensions {tails : List (List ℕ)} {ids : List ℕ}
    (ht : tails.Nodup) (hi : ids.Nodup) : (extendPaths tails ids).Nodup := by
  induction ids with
  | nil => simp [extendPaths]
  | cons i ids ih =>
    obtain ⟨hnot, hids⟩ := List.nodup_cons.mp hi
    rw [extendPaths]
    refine distinct_append (distinct_head i ht) (ih hids) ?_
    intro x hx hm
    obtain ⟨ys,_,hy⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,zs,_,hz⟩ := (mem_extend tails ids x).mp hm
    have hji : j = i := (List.cons.inj (hz.trans hy.symm)).1
    exact hnot (hji ▸ hj)

theorem distinct_paths (N d : ℕ) : (paths N d).Nodup := by
  induction d with
  | zero => simp [paths]
  | succ d ih =>
    rw [paths]
    exact distinct_extensions ih List.nodup_range

/-- Move a single occurrence. This proof makes no distinctness assumption
on the list on the right, which may use a different enumeration order. -/
theorem peel {X : Type*} (x : X) (l : List X) (h : x ∈ l) :
    ∃ r : List X, l.Perm (x::r) := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with hxy | hxs
    · subst y
      exact ⟨ys, List.Perm.refl _⟩
    · obtain ⟨r,hr⟩ := ih hxs
      exact ⟨y::r, (List.Perm.cons y hr).trans (List.Perm.swap _ _ _)⟩

theorem perm_of_distinct_coverage {X : Type*} (l r : List X)
    (hl : l.Nodup) (hlen : l.length = r.length)
    (hcover : ∀ x ∈ l, x ∈ r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact List.Perm.refl _
    | cons y ys => simp at hlen
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hl
    obtain ⟨ys,hp⟩ := peel x r (hcover x (by simp))
    have hsize : xs.length = ys.length := by
      have he := hlen.trans hp.length_eq
      rw [List.length_cons, List.length_cons] at he
      omega
    have htail (y : X) (hy : y ∈ xs) : y ∈ ys := by
      have hh := hp.mem_iff.mp (hcover y (List.mem_cons.mpr (Or.inr hy)))
      rcases List.mem_cons.mp hh with h | h
      · subst y
        exact (hx hy).elim
      · exact h
    exact (List.Perm.cons x (ih ys hxs hsize htail)).trans hp.symm

/-- The sole implementation-dependent step. Expanding one list layer
reduces membership to choosing the given head and the induction tail.
No membership, uniqueness, or permutation condition is assumed. -/
theorem visit_coverage (N d : ℕ) (xs : List ℕ)
    (hlen : xs.length = d) (hall : ∀ i ∈ xs, i < N) :
    xs ∈ Visits.allVisits N d := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [Visits.allVisits]
    | cons i xs => simp at hlen
  | succ d ih =>
    cases xs with
    | nil => simp at hlen
    | cons i xs =>
      have hi : i ∈ List.range N := List.mem_range.mpr (hall i (by simp))
      have hx : xs ∈ Visits.allVisits N d :=
        ih xs (by simpa using hlen) (fun j hj => hall j (List.mem_cons.mpr (Or.inr hj)))
      rw [Visits.allVisits]
      simp only [List.mem_flatMap, List.mem_map]
      first
      | exact ⟨i,hi,xs,hx,rfl⟩
      | exact ⟨xs,hx,i,hi,rfl⟩

/-- All alphabets and lengths, including empty alphabets, empty words
and depths beyond the range needed by the odd cancellation identity. -/
theorem paths_perm_visits (N d : ℕ) :
    (paths N d).Perm (Visits.allVisits N d) := by
  apply perm_of_distinct_coverage _ _ (distinct_paths N d)
  · rw [length_paths, Visits.count_allVisits]
  · intro xs hx
    obtain ⟨hlen,hall⟩ := (mem_paths N d xs).mp hx
    exact visit_coverage N d xs hlen hall

/-- Lines 2298–2312 and 2466–2484. Conditional on volume solvability,
the normalized source formula and the two unsigned directional estimates.
The ordering argument of odd_from_sources is now supplied by paths_perm_visits.
Quantifiers on the uniform constants are unchanged. -/
theorem odd_from_volume {R : ℕ} {S : ℝ → ℝ → ℝ → A} (ι : H →L[ℝ] A)
    (input : ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a → ∃ C N₀ : ℝ, 0 < C ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^J),
      ∃ (U : Set ℝ) (P : ℕ → Op V) (F M : Op V) (D : ℝ → V ≃L[ℝ] V)
        (I : V) (Y : V →L[ℝ] H) (Sfree : A), IsOpen U ∧ (0 : ℝ) ∈ U ∧
        (∀ t ∈ U, ∀ v, D t v = v - F ((M + t • contrast R P) v)) ∧
        (∀ t ∈ U, ∃ v : V, v = I + F ((M + t • contrast R P) v) ∧
          S N k t - Sfree = ι (Y ((M + t • contrast R P) v))) ∧
        ∀ d : ℕ, 1 ≤ d → d < 2*R → d % 2 = 1 →
          ∃ (u₀ : List ℕ → H) (E W : Bool → List ℕ → H), ∀ rev : Bool,
          UnsignedControl R d rev
            (channel (pathValue (outgoing F D 0) M I Y P d) u₀ rev) (E rev) (W rev) ∧
          ∀ xs ∈ Visits.allVisits (2^R) d, ‖E rev xs‖ ≤ C * N^(-a)) :
    OddVariationsGoal R S ι := by
  refine odd_from_sources (V := V) (R := R) (S := S) ι
    (fun d _ _ _ => paths_perm_visits (2^R) d) ?_
  intro J hJ a ha
  obtain ⟨C,N₀,hC,hN₀,hdata⟩ := input J hJ a ha
  refine ⟨C,N₀,hC,hN₀,?_⟩
  intro N hN k hk
  obtain ⟨U,P,F,M,D,I,Y,Sfree,hU,h₀,hD,hfield,hpath⟩ := hdata N hN k hk
  exact ⟨U,P,outgoing F D,M,I,Y,Sfree,hU,h₀,
    outgoing_difference F M (contrast R P) D hD,
    source_from_volume F M (contrast R P) D I Y ι (S N k) Sfree hD hfield,
    hpath⟩

#print axioms outgoing_apply
#print axioms volume_change
#print axioms outgoing_difference
#print axioms background_absorption
#print axioms field_from_volume
#print axioms source_from_volume
#print axioms volume_derivative
#print axioms distinct_append
#print axioms distinct_head
#print axioms distinct_extensions
#print axioms distinct_paths
#print axioms peel
#print axioms perm_of_distinct_coverage
#print axioms visit_coverage
#print axioms paths_perm_visits
#print axioms odd_from_volume

end Helmholtz.Instability.FirstBorn
end
