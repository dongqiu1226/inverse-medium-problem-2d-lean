import Mathlib
import Helmholtz.FiniteIteration

/-!
# Section 4 of the two-dimensional Helmholtz manuscript

* Lines 1253–1271. Finite iteration at all sufficiently small scales, including
  a concrete sufficient hypothesis on kernels acting on complex L².
* Lines 1282 and 1303. A proof of Schur’s test.

No propagation or inverse ray-transform theorem is postulated. Analytic inputs
which have not been derived here are hypotheses of the relevant theorems.
-/

noncomputable section
namespace Helmholtz.Nontrapping

open Helmholtz2D.FiniteIteration
open MeasureTheory Finset

section Scale

variable {q : ℕ}

theorem scales_pos (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j) (n : ℕ) :
    ∀ s ∈ scales σ n, 0 < s := by
  induction n with
  | zero =>
    intro s hs
    have e : s = 1 := by simpa [scales] using hs
    rw [e]
    exact zero_lt_one
  | succ n ih =>
    intro s hs
    rw [scales, Finset.mem_insert, Finset.mem_biUnion] at hs
    rcases hs with rfl | ⟨j, _, hj⟩
    · exact zero_lt_one
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
      exact mul_pos (hσ j) (ih t ht)

theorem scales_nonempty (σ : Fin q → ℝ) (L : ℕ) : (scales σ L).Nonempty :=
  ⟨1, (mem_scales σ L 1).mpr ⟨[], Nat.zero_le _, by simp⟩⟩

theorem factor_nonneg {D : ℝ} (hD : 0 ≤ D) (n : ℕ) : 0 ≤ factor D n := by
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    rw [factor]
    exact add_nonneg zero_le_one (mul_nonneg hD ih)

/-- Uniform choice of a small scale for all rescalings, lines 1267 and 1307. -/
theorem shrink_scales (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j) (L : ℕ)
    {d : ℝ} (hd : 0 < d) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h < d / D →
      ∀ s ∈ scales σ L, 0 < s * h ∧ s * h < d ∧ s ≤ D := by
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image (scales σ L) (fun t => t)
    (scales_nonempty σ L)
  have hDpos := scales_pos σ hσ L D hD
  refine ⟨D, hDpos, ?_⟩
  intro h hh hsmall s hs
  have hsD : s ≤ D := hmax s hs
  have hlt : D * h < d := by
    rw [mul_comm]
    exact (lt_div_iff₀ hDpos).mp hsmall
  exact ⟨mul_pos (scales_pos σ hσ L s hs) hh,
    (mul_le_mul_of_nonneg_right hsD hh.le).trans_lt hlt, hsD⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- An operator estimate for every positive real order, in the actual scale k. -/
def RapidError (A T : ℝ → Fin q → E →+ E) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℝ, 0 < d ∧
    ∀ k : ℝ, 0 < k → k < d → ∀ j x, ‖A k j x - T k j x‖ ≤ C * k ^ M * ‖x‖

/-- A bound independent of the requested order of the final remainder. -/
theorem strict_bound {A T : ℝ → Fin q → E →+ E} {B d : ℝ} (hd : 0 < d)
    (hA : ∀ k : ℝ, 0 < k → k < d → ∀ j x, ‖A k j x‖ ≤ B * ‖x‖)
    (rapid : RapidError A T) :
    ∃ d' : ℝ, 0 < d' ∧ ∀ k : ℝ, 0 < k → k < d' →
      ∀ j x, ‖T k j x‖ ≤ (B + 1) * ‖x‖ := by
  obtain ⟨C, hC, r, hr, err⟩ := rapid 1 zero_lt_one
  refine ⟨min d (min r (1 / (C + 1))), by positivity, ?_⟩
  intro k hk hsmall j x
  obtain ⟨hkd, hrest⟩ := lt_min_iff.mp hsmall
  obtain ⟨hkr, hkc⟩ := lt_min_iff.mp hrest
  have hCk : C * k ≤ 1 := by
    have h := (lt_div_iff₀ (show 0 < C + 1 by positivity)).mp hkc
    nlinarith only [h, hk]
  have he := err k hk hkr j x
  rw [Real.rpow_one, norm_sub_rev] at he
  calc
    ‖T k j x‖ = ‖(T k j x - A k j x) + A k j x‖ := by rw [sub_add_cancel]
    _ ≤ ‖T k j x - A k j x‖ + ‖A k j x‖ := norm_add_le _ _
    _ ≤ 1 * ‖x‖ + B * ‖x‖ := add_le_add
      (he.trans (mul_le_mul_of_nonneg_right hCk (norm_nonneg _))) (hA k hk hkd j x)
    _ = _ := by ring

/-- Conclusion of Lemma 4.9. The leading C is chosen before M.
The last scale r attains the maximum, including for q = 0. -/
def ScaleEstimate (σ : Fin q → ℝ) (L : ℕ) (u g : ℝ → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 0 < M →
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ →
        ∃ r ∈ scales σ L, (∀ s ∈ scales σ L, ‖u (s*h)‖ ≤ ‖u (r*h)‖) ∧
          ‖u h‖ ≤ C * (∑ s ∈ scales σ L, ‖g (s*h)‖) + C' * h ^ M * ‖u (r*h)‖

/-- Lemma 4.9 for a filtration of additive submonoids. A and T denote the
signed operators, i.e. A is minus the A in the manuscript. -/
theorem uniform_iteration (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (A T : ℝ → Fin q → E →+ E) (u g : ℝ → E) (V : ℝ → AddSubmonoid E)
    {a b γ B d : ℝ} {L : ℕ} (hB : 0 ≤ B) (hd : 0 < d)
    (top : ∀ x, x ∈ V b)
    (bottom : ∀ t < a, ∀ x ∈ V t, x = (0 : E))
    (shift : ∀ k : ℝ, 0 < k → k < d → ∀ j t x, x ∈ V t → T k j x ∈ V (t - γ))
    (gap : b - a < (L : ℝ) * γ)
    (eqn : ∀ k : ℝ, 0 < k → k < d →
      u k = g k + ∑ j : Fin q, A k j (u (σ j * k)))
    (hA : ∀ k : ℝ, 0 < k → k < d → ∀ j x, ‖A k j x‖ ≤ B * ‖x‖)
    (rapid : RapidError A T) :
    ScaleEstimate σ L u g := by
  have hB' : 0 ≤ B + 1 := by positivity
  let F := factor ((q : ℝ) * (B + 1)) L
  have hF : 0 ≤ F := factor_nonneg (by positivity) L
  refine ⟨F, hF, ?_⟩
  intro M hM
  obtain ⟨d₁, hd₁, ht⟩ := strict_bound hd hA rapid
  obtain ⟨c, hc, d₂, hd₂, err⟩ := rapid M hM
  have hd' : 0 < min d (min d₁ d₂) := by positivity
  obtain ⟨D, hD, small⟩ := shrink_scales σ hσ L hd'
  refine ⟨F * q * (c * D ^ M), by positivity, min d (min d₁ d₂) / D, by positivity, ?_⟩
  intro h hh hh'
  let S : ℝ → Fin q → E →+ E := fun s j => T (s*h) j
  let R : ℝ → Fin q → E →+ E := fun s j => A (s*h) j - T (s*h) j
  let ε := c * D ^ M * h ^ M
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hs (s : ℝ) (hs : s ∈ scales σ L) :
      0 < s*h ∧ s*h < d ∧ s*h < d₁ ∧ s*h < d₂ ∧ s ≤ D := by
    obtain ⟨h1, h2, h3⟩ := small h hh hh' s hs
    rw [lt_min_iff, lt_min_iff] at h2
    exact ⟨h1, h2.1, h2.2.1, h2.2.2, h3⟩
  have heq (s : ℝ) (hmem : s ∈ scales σ L) :
      u (s*h) = g (s*h) + ∑ j : Fin q, (S s j (u (σ j * s * h)) +
        R s j (u (σ j * s * h))) := by
    obtain ⟨h1, h2, _⟩ := hs s hmem
    rw [eqn (s*h) h1 h2]
    apply congrArg (g (s*h) + ·)
    refine Finset.sum_congr rfl ?_
    intro j _
    change A (s*h) j (u (σ j * (s*h))) =
      T (s*h) j (u (σ j * s * h)) +
        (A (s*h) j (u (σ j * s * h)) - T (s*h) j (u (σ j * s * h)))
    rw [mul_assoc]
    abel
  have hR (s : ℝ) (hmem : s ∈ scales σ L) (j : Fin q) (x : E) :
      ‖R s j x‖ ≤ ε * ‖x‖ := by
    obtain ⟨h1, _, _, h4, h5⟩ := hs s hmem
    have h6 := Real.rpow_le_rpow h1.le (mul_le_mul_of_nonneg_right h5 hh.le) hM.le
    rw [Real.mul_rpow hD.le hh.le] at h6
    have hc' : c * (s*h) ^ M ≤ ε := by
      unfold ε
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h6 hc
    exact (err (s*h) h1 h4 j x).trans (mul_le_mul_of_nonneg_right hc' (norm_nonneg x))
  obtain ⟨r, hr, hmax, hfinal⟩ := finite_iteration σ S R (fun s => u (s*h))
    (fun s => g (s*h)) V hB' hε top bottom
    (fun s hs' => shift (s*h) (hs s hs').1 (hs s hs').2.1)
    gap heq (fun s hs' => ht (s*h) (hs s hs').1 (hs s hs').2.2.1) hR
  refine ⟨r, hr, hmax, ?_⟩
  simp only [one_mul] at hfinal
  refine hfinal.trans_eq ?_
  unfold F ε
  ring

#print axioms scales_pos
#print axioms scales_nonempty
#print axioms factor_nonneg
#print axioms shrink_scales
#print axioms strict_bound
#print axioms uniform_iteration

end Scale

section Kernel

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Signal := Lp (α := Plane) ℂ 2

/-- Extend the weight by its upper bound outside the spatial support.
In particular the top subspace is all of L², even for unrestricted inputs. -/
def extension (S : Set Plane) (w : Plane → ℝ) (b : ℝ) (x : Plane) : ℝ := by
  classical
  exact if x ∈ S then w x else b

def level (v : Plane → ℝ) (t : ℝ) : AddSubmonoid Signal where
  carrier := {f | ∀ᵐ x : Plane ∂volume, t < v x → f x = 0}
  zero_mem' := by
    change ∀ᵐ x : Plane ∂volume, t < v x → (0 : Signal) x = 0
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
    exact fun _ => hx
  add_mem' := by
    intro f g hf hg
    change ∀ᵐ x : Plane ∂volume, t < v x → f x = 0 at hf
    change ∀ᵐ x : Plane ∂volume, t < v x → g x = 0 at hg
    change ∀ᵐ x : Plane ∂volume, t < v x → (f + g) x = 0
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hfx hgx hx
    intro h
    change (f + g) x = f x + g x at hx
    rw [hx, hfx h, hgx h, add_zero]

theorem level_top {v : Plane → ℝ} {b : ℝ} (hb : ∀ x, v x ≤ b) (f : Signal) :
    f ∈ level v b := by
  change ∀ᵐ x : Plane ∂volume, b < v x → f x = 0
  filter_upwards with x
  exact fun h => False.elim ((not_lt_of_ge (hb x)) h)

theorem level_bottom {v : Plane → ℝ} {a : ℝ} (ha : ∀ x, a ≤ v x) (t : ℝ)
    (ht : t < a) (f : Signal) (hf : f ∈ level v t) : f = 0 := by
  change ∀ᵐ x : Plane ∂volume, t < v x → f x = 0 at hf
  apply Lp.ext
  filter_upwards [hf, Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hfx hx
  exact (hfx (ht.trans_le (ha x))).trans hx.symm

/-- Ordinary integral kernels. Integrability is part of the representation,
so an undefined integral cannot certify a kernel formula. -/
def OrderedKernel (S : Set Plane) (w : Plane → ℝ) (γ : ℝ) (T : Signal →+ Signal) : Prop :=
  ∃ K : Plane → Plane → ℂ,
    (∀ f : Signal, ∀ᵐ x : Plane ∂volume,
      Integrable (fun y : Plane => K x y * f y) ∧
        T f x = ∫ y : Plane, K x y * f y) ∧
    (∀ᵐ x : Plane ∂volume, ∀ᵐ y : Plane ∂volume,
      K x y ≠ 0 → x ∈ S ∧ y ∈ S ∧ w x + γ ≤ w y)

/-- The one-step support gain follows from the kernel condition, not from
the norm bound. It applies to all L² representatives up to a.e. equality. -/
theorem kernel_shift {S : Set Plane} {w : Plane → ℝ} {γ : ℝ} {T : Signal →+ Signal}
    (hT : OrderedKernel S w γ T) (b t : ℝ) (f : Signal)
    (hf : f ∈ level (extension S w b) t) :
    T f ∈ level (extension S w b) (t - γ) := by
  obtain ⟨K, rep, supp⟩ := hT
  change ∀ᵐ y : Plane ∂volume, t < extension S w b y → f y = 0 at hf
  change ∀ᵐ x : Plane ∂volume, t - γ < extension S w b x → T f x = 0
  filter_upwards [rep f, supp] with x hx hs
  intro ht
  rw [hx.2]
  apply integral_eq_zero_of_ae
  filter_upwards [hs, hf] with y hsy hfy
  change K x y * f y = 0
  by_cases h : K x y = 0
  · rw [h, zero_mul]
  obtain ⟨hxs, hys, hgap⟩ := hsy h
  have hgain : extension S w b x + γ ≤ extension S w b y := by
    simpa [extension, hxs, hys] using hgap
  rw [hfy (by linarith only [ht, hgain]), mul_zero]

/-- Lemma 4.9 with minus sign as printed, for kernels represented by
ordinary integrals. For distribution kernels use uniform_iteration with
a separately justified support mapping property. -/
theorem kernel_iteration {q : ℕ} (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (A T : ℝ → Fin q → Signal →+ Signal) (u g : ℝ → Signal)
    (S : Set Plane) (w : Plane → ℝ) {a b γ B d : ℝ} {L : ℕ}
    (hB : 0 ≤ B) (hd : 0 < d) (hab : a ≤ b) (hw : ∀ x ∈ S, a ≤ w x ∧ w x ≤ b)
    (kernels : ∀ k : ℝ, 0 < k → k < d → ∀ j, OrderedKernel S w γ (T k j))
    (gap : b - a < (L : ℝ) * γ)
    (eqn : ∀ k : ℝ, 0 < k → k < d →
      u k = g k - ∑ j : Fin q, A k j (u (σ j * k)))
    (hA : ∀ k : ℝ, 0 < k → k < d → ∀ j x, ‖A k j x‖ ≤ B * ‖x‖)
    (rapid : RapidError (fun k j => -A k j) T) :
    ScaleEstimate σ L u g := by
  have bounds (x : Plane) : a ≤ extension S w b x ∧ extension S w b x ≤ b := by
    by_cases hx : x ∈ S
    · simpa [extension, hx] using hw x hx
    · simp [extension, hx, hab]
  refine uniform_iteration σ hσ (fun k j => -A k j) T u g (level (extension S w b))
    hB hd (level_top (fun x => (bounds x).2)) (level_bottom (fun x => (bounds x).1))
    (fun k hk hd' j => kernel_shift (kernels k hk hd' j) b) gap ?_ ?_ rapid
  · intro k hk hd'
    change u k = g k + ∑ j : Fin q, -(A k j (u (σ j * k)))
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
    exact eqn k hk hd'
  · intro k hk hd' j x
    change ‖-(A k j x)‖ ≤ B * ‖x‖
    rw [norm_neg]
    exact hA k hk hd' j x

#print axioms level_top
#print axioms level_bottom
#print axioms kernel_shift
#print axioms kernel_iteration

/-- Weak support test for operators whose kernels need not be functions.
The two factors have disjoint supports relative to the order relation.
Passing from distributional kernel support on smooth test functions to
this L² version remains a separate density argument. -/
def OrderedPairings (v : Plane → ℝ) (γ : ℝ) (T : Signal →+ Signal) : Prop :=
  ∀ t : ℝ, ∀ f : Signal, (∀ᵐ y : Plane ∂volume, t < v y → f y = 0) →
    ∀ g : Signal, (∀ᵐ x : Plane ∂volume, v x ≤ t - γ → g x = 0) →
      inner ℂ g (T f) = 0

/-- Test against the L² indicator of the forbidden portion of T f. -/
theorem pairing_shift {v : Plane → ℝ} {γ : ℝ} {T : Signal →+ Signal}
    (hv : Measurable v) (test : OrderedPairings v γ T)
    (t : ℝ) (f : Signal) (hf : f ∈ level v t) : T f ∈ level v (t - γ) := by
  let S := {x : Plane | t - γ < v x}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hv
  have hmem := MemLp.indicator hs (Lp.memLp (T f))
  let g : Signal := hmem.toLp (S.indicator (fun x => T f x))
  have hg : ∀ᵐ x : Plane ∂volume, g x = S.indicator (fun y => T f y) x :=
    hmem.coeFn_toLp
  have support : ∀ᵐ x : Plane ∂volume, v x ≤ t - γ → g x = 0 := by
    filter_upwards [hg] with x hx
    intro hle
    have hn : x ∉ S := not_lt_of_ge hle
    exact hx.trans (Set.indicator_of_notMem hn _)
  have hzero : inner ℂ g (T f) = 0 := test t f hf g support
  have hself : inner ℂ g g = inner ℂ g (T f) := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    by_cases h : x ∈ S
    · have he : g x = T f x := hx.trans (Set.indicator_of_mem h _)
      rw [he]
    · have he : g x = 0 := hx.trans (Set.indicator_of_notMem h _)
      simp [he]
  have heq : g = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (hself.trans hzero)
  change ∀ᵐ x : Plane ∂volume, t - γ < v x → T f x = 0
  filter_upwards [hg, Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx hz
  intro h
  have hgx : g x = T f x := hx.trans (Set.indicator_of_mem (show x ∈ S from h) _)
  rw [heq] at hgx
  exact hgx.symm.trans hz

/-- Lemma 4.9 under the L² pairing version of the support assumption.
This route does not require an integral formula for the kernel. -/
theorem pairing_iteration {q : ℕ} (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (A T : ℝ → Fin q → Signal →+ Signal) (u g : ℝ → Signal)
    (v : Plane → ℝ) {a b γ B d : ℝ} {L : ℕ} (hv : Measurable v)
    (hB : 0 ≤ B) (hd : 0 < d) (bounds : ∀ x, a ≤ v x ∧ v x ≤ b)
    (pairs : ∀ k : ℝ, 0 < k → k < d → ∀ j, OrderedPairings v γ (T k j))
    (gap : b - a < (L : ℝ) * γ)
    (eqn : ∀ k : ℝ, 0 < k → k < d →
      u k = g k + ∑ j : Fin q, A k j (u (σ j * k)))
    (hA : ∀ k : ℝ, 0 < k → k < d → ∀ j x, ‖A k j x‖ ≤ B * ‖x‖)
    (rapid : RapidError A T) :
    ScaleEstimate σ L u g :=
  uniform_iteration σ hσ A T u g (level v) hB hd
    (level_top fun x => (bounds x).2) (level_bottom fun x => (bounds x).1)
    (fun k hk hd' j => pairing_shift hv (pairs k hk hd' j)) gap eqn hA rapid

#print axioms pairing_shift
#print axioms pairing_iteration

end Kernel

section Schur

/-- L² norm with respect to physical space volume. -/
theorem signal_energy (f : Signal) :
    ‖f‖ ^ 2 = ∫ x : Plane, ‖f x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) f f)

/-- Weighted Cauchy–Schwarz for one row of a kernel, proved by completing
a square. The denominator is a positive upper bound for the row mass,
so the estimate includes zero rows. -/
theorem row_bound {a : ℝ} (ha : 0 < a) (k f : Plane → ℂ)
    (hk : Integrable (fun y => ‖k y‖))
    (hm : (∫ y, ‖k y‖) ≤ a)
    (hi : Integrable (fun y => k y * f y))
    (hj : Integrable (fun y => ‖k y‖ * ‖f y‖ ^ 2)) :
    ‖∫ y, k y * f y‖ ^ 2 ≤ a * ∫ y, ‖k y‖ * ‖f y‖ ^ 2 := by
  have hp : Integrable (fun y => ‖k y‖ * ‖f y‖) := by
    simpa only [norm_mul] using hi.norm
  let t := ∫ y, ‖k y‖ * ‖f y‖
  have ht : ‖∫ y, k y * f y‖ ≤ t := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun y => k y * f y)
  have hineq :
      (∫ y, (2 * a * t) * (‖k y‖ * ‖f y‖)) ≤
        ∫ y, a ^ 2 * (‖k y‖ * ‖f y‖ ^ 2) + t ^ 2 * ‖k y‖ := by
    refine integral_mono (hp.const_mul _) ((hj.const_mul _).add (hk.const_mul _)) ?_
    intro y
    change 2 * a * t * (‖k y‖ * ‖f y‖) ≤
      a ^ 2 * (‖k y‖ * ‖f y‖ ^ 2) + t ^ 2 * ‖k y‖
    nlinarith only [mul_nonneg (norm_nonneg (k y)) (sq_nonneg (a * ‖f y‖ - t))]
  rw [integral_add (hj.const_mul _) (hk.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hineq
  have ht2 : t ^ 2 ≤ a * ∫ y, ‖k y‖ * ‖f y‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ ha
    have hm' := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
    change 2 * a * t * t ≤ _ at hineq
    nlinarith only [hineq, hm']
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ht2

/-- Fubini's integrability condition follows from the column bound and f ∈ L². -/
theorem weighted_kernel_integrable (K : Plane → Plane → ℂ) (f : Signal)
    {b : ℝ} (hK : Measurable (Function.uncurry K))
    (col : ∀ᵐ y : Plane ∂volume, Integrable (fun x => ‖K x y‖) ∧
      (∫ x, ‖K x y‖) ≤ b) :
    Integrable (Function.uncurry (fun x y => ‖K x y‖ * ‖f y‖ ^ 2))
      ((volume : Measure Plane).prod (volume : Measure Plane)) := by
  let W := fun p : Plane × Plane => ‖K p.1 p.2‖ * ‖f p.2‖ ^ 2
  have hf : Measurable (fun y : Plane => f y) := (Lp.stronglyMeasurable f).measurable
  have hw : StronglyMeasurable W := by
    have hk' : Measurable (fun p : Plane × Plane => K p.1 p.2) := hK
    exact (hk'.norm.mul ((hf.comp measurable_snd).norm.pow_const 2)).stronglyMeasurable
  change Integrable W ((volume : Measure Plane).prod (volume : Measure Plane))
  refine (integrable_prod_iff' hw.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [col] with y hy
    exact hy.1.mul_const (‖f y‖ ^ 2)
  · have hs : Integrable (fun y : Plane => ‖f y‖ ^ 2) := (Lp.memLp f).norm.integrable_sq
    refine (hs.const_mul b).mono_nonneg
      (hw.norm.integral_prod_left' (μ := (volume : Measure Plane))).aestronglyMeasurable ?_ ?_
    · filter_upwards with y
      exact integral_nonneg (fun _ => norm_nonneg _)
    · filter_upwards [col] with y hy
      change (∫ x : Plane, ‖‖K x y‖ * ‖f y‖ ^ 2‖) ≤ b * ‖f y‖ ^ 2
      have heq (x : Plane) : ‖‖K x y‖ * ‖f y‖ ^ 2‖ = ‖K x y‖ * ‖f y‖ ^ 2 :=
        Real.norm_of_nonneg (by positivity)
      simp_rw [heq]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)

/-- Schur's test, used at lines 1282 and 1303 of the block argument.
Both the row and column bounds are essential. The conclusion bounds a
given integral operator on L² without assuming any operator norm bound. -/
theorem schur (K : Plane → Plane → ℂ) (f g : Signal) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hK : Measurable (Function.uncurry K))
    (row : ∀ᵐ x : Plane ∂volume, Integrable (fun y => ‖K x y‖) ∧
      (∫ y, ‖K x y‖) ≤ a)
    (col : ∀ᵐ y : Plane ∂volume, Integrable (fun x => ‖K x y‖) ∧
      (∫ x, ‖K x y‖) ≤ b)
    (rep : ∀ᵐ x : Plane ∂volume, Integrable (fun y => K x y * f y) ∧
      g x = ∫ y : Plane, K x y * f y) :
    ‖g‖ ≤ Real.sqrt (a * b) * ‖f‖ := by
  have hw := weighted_kernel_integrable K f hK col
  have hg : Integrable (fun x : Plane => ‖g x‖ ^ 2) := (Lp.memLp g).norm.integrable_sq
  have hf : Integrable (fun y : Plane => ‖f y‖ ^ 2) := (Lp.memLp f).norm.integrable_sq
  have h1 : (∫ x : Plane, ‖g x‖ ^ 2) ≤
      ∫ x : Plane, a * ∫ y : Plane, ‖K x y‖ * ‖f y‖ ^ 2 := by
    refine integral_mono_ae hg (hw.integral_prod_left.const_mul a) ?_
    filter_upwards [row, rep, hw.prod_right_ae] with x hx rx wx
    change ‖g x‖ ^ 2 ≤ a * ∫ y, ‖K x y‖ * ‖f y‖ ^ 2
    rw [rx.2]
    exact row_bound ha (K x) f hx.1 hx.2 rx.1 wx
  have h2 : (∫ y : Plane, ∫ x : Plane, ‖K x y‖ * ‖f y‖ ^ 2) ≤
      ∫ y : Plane, b * ‖f y‖ ^ 2 := by
    refine integral_mono_ae hw.integral_prod_right (hf.const_mul b) ?_
    filter_upwards [col] with y hy
    change (∫ x : Plane, ‖K x y‖ * ‖f y‖ ^ 2) ≤ b * ‖f y‖ ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)
  rw [integral_const_mul, integral_integral_swap hw] at h1
  rw [integral_const_mul] at h2
  have hsq : ‖g‖ ^ 2 ≤ (Real.sqrt (a*b) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha.le hb), signal_energy g, signal_energy f,
      mul_assoc a b]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 ha.le)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

#print axioms signal_energy
#print axioms row_bound
#print axioms weighted_kernel_integrable
#print axioms schur

end Schur

end Helmholtz.Nontrapping
end
