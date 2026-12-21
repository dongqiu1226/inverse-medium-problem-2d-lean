import Mathlib

/-!
# The finite-scale argument in Lemma 4.9

Source: main.tex, lines 1253–1271. Work at a fixed h, with u s representing
u_(s h). T and R include the minus sign in front of the operators in the paper.
T is the strictly supported part, R the small error. We only require estimates
on the scales visited. The operator-kernel argument that produces the filtration
and the uniform error bound is a separate analytic obligation.
-/

noncomputable section
namespace Helmholtz2D.FiniteIteration

/-- A chain along the support of successive kernels gains at least n * γ. -/
theorem chain_gain (w : ℕ → ℝ) (γ : ℝ) (n : ℕ)
    (rise : ∀ i < n, w i + γ ≤ w (i+1)) :
    w 0 + (n : ℝ) * γ ≤ w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => rise i (Nat.lt_succ_of_lt hi))
    have h' := rise n (Nat.lt_succ_self n)
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith only [h, h']

theorem no_chain (w : ℕ → ℝ) {a b γ : ℝ} {L : ℕ}
    (gap : b - a < (L : ℝ) * γ) (lower : a ≤ w 0) (upper : w L ≤ b) :
    ¬ (∀ i < L, w i + γ ≤ w (i+1)) := by
  intro rise
  linarith only [gap, lower, upper, chain_gain w γ L rise]

variable {q : ℕ}

/-- A finite set of multipliers. Repeated values are counted only once. -/
def scales (σ : Fin q → ℝ) : ℕ → Finset ℝ
  | 0 => {1}
  | n+1 => insert 1 (Finset.univ.biUnion fun j : Fin q =>
      (scales σ n).image (fun s => σ j * s))

theorem mem_scales (σ : Fin q → ℝ) (n : ℕ) (s : ℝ) :
    s ∈ scales σ n ↔
      ∃ w : List (Fin q), w.length ≤ n ∧ (w.map σ).prod = s := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro h
      have e : s = 1 := by simpa [scales] using h
      exact ⟨[], le_rfl, by simp [e]⟩
    · rintro ⟨w, hw, rfl⟩
      cases w with
      | nil => simp [scales]
      | cons j w => simp at hw
  | succ n ih =>
    rw [scales, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro (rfl | ⟨j, _, hj⟩)
      · exact ⟨[], Nat.zero_le _, by simp⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨w, hw, e⟩ := (ih t).mp ht
        exact ⟨j :: w, Nat.succ_le_succ hw, by simp [e]⟩
    · rintro ⟨w, hw, rfl⟩
      cases w with
      | nil => exact Or.inl (by simp)
      | cons j w =>
        refine Or.inr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
        exact ⟨(w.map σ).prod, (ih _).mpr ⟨w, Nat.le_of_succ_le_succ hw, rfl⟩, by simp⟩

private theorem one_mem (σ : Fin q → ℝ) (L : ℕ) : 1 ∈ scales σ L :=
  (mem_scales σ L 1).mpr ⟨[], Nat.zero_le _, by simp⟩

private theorem push_scale {σ : Fin q → ℝ} {s : ℝ} {m : ℕ}
    (hs : s ∈ scales σ m) (j : Fin q) : σ j * s ∈ scales σ (m+1) := by
  rw [scales, Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩

private theorem enlarge {σ : Fin q → ℝ} {s : ℝ} {m L : ℕ}
    (hs : s ∈ scales σ m) (hm : m ≤ L) : s ∈ scales σ L := by
  obtain ⟨w, hw, e⟩ := (mem_scales σ m s).mp hs
  exact (mem_scales σ L s).mpr ⟨w, hw.trans hm, e⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- The term involving u after n substitutions using only the strict parts. -/
def walk (σ : Fin q → ℝ) (T : ℝ → Fin q → E →+ E) (u : ℝ → E) :
    ℕ → ℝ → E
  | 0, s => u s
  | n+1, s => ∑ j : Fin q, T s j (walk σ T u n (σ j * s))

private theorem sum_in (V : AddSubmonoid E) (f : Fin q → E)
    (hf : ∀ j, f j ∈ V) (J : Finset (Fin q)) : (∑ j ∈ J, f j) ∈ V := by
  induction J using Finset.induction_on with
  | empty => simpa using V.zero_mem
  | insert j J hj ih =>
    rw [Finset.sum_insert hj]
    exact V.add_mem (hf j) ih

/-- V t denotes a support condition at potential level t. Only the one-step
mapping property is assumed, on the exact finite set of required scales. -/
theorem support_after (σ : Fin q → ℝ) (T : ℝ → Fin q → E →+ E)
    (u : ℝ → E) (V : ℝ → AddSubmonoid E) {b γ : ℝ} {L : ℕ}
    (top : ∀ x, x ∈ V b)
    (shift : ∀ s ∈ scales σ L, ∀ j t x, x ∈ V t → T s j x ∈ V (t-γ))
    (n m : ℕ) (hm : m+n ≤ L) (s : ℝ) (hs : s ∈ scales σ m) :
    walk σ T u n s ∈ V (b - (n : ℝ)*γ) := by
  induction n generalizing m s with
  | zero => simpa [walk] using top (u s)
  | succ n ih =>
    rw [walk, Nat.cast_succ, show b - ((n : ℝ)+1)*γ = (b - (n : ℝ)*γ) - γ by ring]
    refine sum_in (V (b - (n : ℝ)*γ - γ))
      (fun j : Fin q => T s j (walk σ T u n (σ j * s))) ?_ Finset.univ
    intro j
    exact shift s (enlarge hs (by omega)) j (b - (n : ℝ)*γ)
      (walk σ T u n (σ j * s)) (ih (m+1) (by omega) (σ j * s) (push_scale hs j))

theorem strict_vanishes (σ : Fin q → ℝ) (T : ℝ → Fin q → E →+ E)
    (u : ℝ → E) (V : ℝ → AddSubmonoid E) {a b γ : ℝ} {L : ℕ}
    (top : ∀ x, x ∈ V b)
    (bottom : ∀ t < a, ∀ x ∈ V t, x = (0 : E))
    (shift : ∀ s ∈ scales σ L, ∀ j t x, x ∈ V t → T s j x ∈ V (t-γ))
    (gap : b - a < (L : ℝ)*γ) :
    walk σ T u L 1 = 0 := by
  exact bottom (b - (L : ℝ)*γ) (by linarith only [gap]) _
    (support_after σ T u V (b := b) (γ := γ) (L := L)
      top shift L 0 (by omega) 1 (one_mem σ 0))

/-- The geometric factor 1 + D + ⋯ + D^(n-1), defined also for D = 1. -/
def factor (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 + D * factor D n

private theorem uniform_sum (f : Fin q → E) (C : ℝ) (hf : ∀ j, ‖f j‖ ≤ C) :
    ‖∑ j : Fin q, f j‖ ≤ (q : ℝ) * C := by
  calc
    _ ≤ ∑ j : Fin q, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin q, C := Finset.sum_le_sum fun j _ => hf j
    _ = _ := by simp

/-- At each substitution only the strict part is iterated. The small part
is applied to the original u, keeping the accumulated error linear in ε. -/
theorem difference_bound (σ : Fin q → ℝ) (T R : ℝ → Fin q → E →+ E)
    (u g : ℝ → E) {L : ℕ} {B ε G U : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (eqn : ∀ s ∈ scales σ L, u s = g s +
      ∑ j : Fin q, (T s j (u (σ j * s)) + R s j (u (σ j * s))))
    (hT : ∀ s ∈ scales σ L, ∀ j x, ‖T s j x‖ ≤ B * ‖x‖)
    (hR : ∀ s ∈ scales σ L, ∀ j x, ‖R s j x‖ ≤ ε * ‖x‖)
    (hg : ∀ s ∈ scales σ L, ‖g s‖ ≤ G)
    (hu : ∀ s ∈ scales σ L, ‖u s‖ ≤ U)
    (n m : ℕ) (hm : m+n ≤ L) (s : ℝ) (hs : s ∈ scales σ m) :
    ‖u s - walk σ T u n s‖ ≤ factor ((q : ℝ)*B) n * (G + q*ε*U) := by
  induction n generalizing m s with
  | zero => simp [walk, factor]
  | succ n ih =>
    have hsL := enlarge hs (show m ≤ L by omega)
    have term (j : Fin q) :
        ‖(T s j (u (σ j * s)) + R s j (u (σ j * s))) -
          T s j (walk σ T u n (σ j * s))‖ ≤
        B * (factor ((q : ℝ)*B) n * (G + q*ε*U)) + ε * U := by
      have hw := ih (m+1) (by omega) (σ j * s) (push_scale hs j)
      have hU := hu (σ j * s) (enlarge (push_scale hs j) (by omega))
      rw [add_sub_right_comm, ← map_sub]
      exact (norm_add_le _ _).trans (add_le_add
        ((hT s hsL j _).trans (mul_le_mul_of_nonneg_left hw hB))
        ((hR s hsL j _).trans (mul_le_mul_of_nonneg_left hU hε)))
    have hsum := uniform_sum (fun j : Fin q =>
      (T s j (u (σ j * s)) + R s j (u (σ j * s))) -
        T s j (walk σ T u n (σ j * s)))
      (B * (factor ((q : ℝ)*B) n * (G + q*ε*U)) + ε * U) term
    rw [walk, eqn s hsL, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine (norm_add_le _ _).trans ((add_le_add (hg s hsL) hsum).trans ?_)
    simp only [factor]
    exact le_of_eq (by ring)

/-- Finite-scale estimate. The witness r realizes the maximum over all
products of length at most L. For the paper one needs ε = C_M h^M. -/
theorem finite_iteration (σ : Fin q → ℝ) (T R : ℝ → Fin q → E →+ E)
    (u g : ℝ → E) (V : ℝ → AddSubmonoid E)
    {a b γ B ε : ℝ} {L : ℕ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (top : ∀ x, x ∈ V b)
    (bottom : ∀ t < a, ∀ x ∈ V t, x = (0 : E))
    (shift : ∀ s ∈ scales σ L, ∀ j t x, x ∈ V t → T s j x ∈ V (t-γ))
    (gap : b - a < (L : ℝ)*γ)
    (eqn : ∀ s ∈ scales σ L, u s = g s +
      ∑ j : Fin q, (T s j (u (σ j * s)) + R s j (u (σ j * s))))
    (hT : ∀ s ∈ scales σ L, ∀ j x, ‖T s j x‖ ≤ B * ‖x‖)
    (hR : ∀ s ∈ scales σ L, ∀ j x, ‖R s j x‖ ≤ ε * ‖x‖) :
    ∃ r ∈ scales σ L, (∀ t ∈ scales σ L, ‖u t‖ ≤ ‖u r‖) ∧
      ‖u 1‖ ≤ factor ((q : ℝ)*B) L * (∑ t ∈ scales σ L, ‖g t‖) +
        factor ((q : ℝ)*B) L * q * ε * ‖u r‖ := by
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (scales σ L) (fun t => ‖u t‖)
    ⟨1, one_mem σ L⟩
  refine ⟨r, hr, hmax, ?_⟩
  have hg (s : ℝ) (hs : s ∈ scales σ L) :
      ‖g s‖ ≤ ∑ t ∈ scales σ L, ‖g t‖ :=
    Finset.single_le_sum (f := fun t => ‖g t‖) (fun _ _ => norm_nonneg _) hs
  have h := difference_bound σ T R u g hB hε eqn hT hR hg hmax L 0 (by omega) 1 (one_mem σ 0)
  rw [strict_vanishes σ T u V (a := a) (b := b) (γ := γ) (L := L)
    top bottom shift gap, sub_zero] at h
  exact h.trans_eq (by ring)

#print axioms one_mem
#print axioms push_scale
#print axioms enlarge
#print axioms sum_in
#print axioms uniform_sum
#print axioms chain_gain
#print axioms no_chain
#print axioms mem_scales
#print axioms support_after
#print axioms strict_vanishes
#print axioms difference_bound
#print axioms finite_iteration

end Helmholtz2D.FiniteIteration
end
