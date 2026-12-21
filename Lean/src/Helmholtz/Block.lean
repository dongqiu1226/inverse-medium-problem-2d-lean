import Mathlib
import Helmholtz.DistributionIteration
import Helmholtz.Data

/-!
# Proposition 4.1, reduction to window estimates
Source lines 758–767, 1273–1352, 1378–1383.

The operators producing the cutoffs and the high-frequency parametrix
are not constructed here. The statements expose the estimates needed
from these constructions. Windows use the Lebesgue integral of e(k)².
-/

noncomputable section
namespace Helmholtz.Nontrapping
open MeasureTheory Finset Helmholtz2D.FiniteIteration

def window (e : ℝ → ℝ) (a b h : ℝ) : ℝ :=
  Real.sqrt (h * ∫ k in Set.Icc (a/h) (b/h), e k ^ 2)

theorem window_nonneg (e : ℝ → ℝ) (a b h : ℝ) : 0 ≤ window e a b h :=
  Real.sqrt_nonneg _

theorem window_sq (e : ℝ → ℝ) (a b : ℝ) {h : ℝ} (hh : 0 < h) :
    window e a b h ^ 2 = h * ∫ k in Set.Icc (a/h) (b/h), e k ^ 2 := by
  exact Real.sq_sqrt (mul_nonneg hh.le (integral_nonneg fun _ => sq_nonneg _))

theorem normalized_length (a b : ℝ) {h : ℝ} (hh : 0 < h) (hab : a ≤ b) (z : ℝ) :
    h * (∫ _k in Set.Icc (a/h) (b/h), z) = (b - a) * z := by
  rw [setIntegral_const, Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right hab hh.le),
    smul_eq_mul]
  field_simp
  <;> ring

/-- From pointwise error control to the normalized window in (4.1). -/
theorem window_sup {e : ℝ → ℝ} {a b h δ : ℝ} (hh : 0 < h) (hab : a ≤ b)
    (hδ : 0 ≤ δ)
    (hi : IntegrableOn (fun k => e k ^ 2) (Set.Icc (a/h) (b/h)))
    (he : ∀ k ∈ Set.Icc (a/h) (b/h), 0 ≤ e k ∧ e k ≤ δ) :
    window e a b h ≤ Real.sqrt (b - a) * δ := by
  apply (sq_le_sq₀ (window_nonneg _ _ _ _) (by positivity)).mp
  rw [window_sq e a b hh, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    ← normalized_length a b hh hab]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hi (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      (fun k hk => pow_le_pow_left₀ (he k hk).1 (he k hk).2 2)) hh.le

/-- Control the window of e_v by that of e (lines 1347–1350).
The factor h^μ in the manuscript is at most one for 0 < h ≤ 1. -/
theorem window_perturbation {e v : ℝ → ℝ} {a b h C Y : ℝ}
    (hh : 0 < h) (hab : a ≤ b) (hC : 0 ≤ C) (hy : 0 ≤ Y)
    (hi : IntegrableOn (fun k => e k ^ 2) (Set.Icc (a/h) (b/h)))
    (hv : IntegrableOn (fun k => v k ^ 2) (Set.Icc (a/h) (b/h)))
    (he : ∀ k ∈ Set.Icc (a/h) (b/h), 0 ≤ v k ∧ v k ≤ C * (e k + Y)) :
    window v a b h ≤ 2 * C * (window e a b h + Real.sqrt (b-a) * Y) := by
  let I := Set.Icc (a/h) (b/h)
  have hconst : IntegrableOn (fun _ : ℝ => Y ^ 2) I :=
    integrableOn_const measure_Icc_lt_top.ne
  have hle : (∫ k in I, v k ^ 2) ≤ ∫ k in I, 2*C^2 * (e k ^ 2 + Y ^ 2) := by
    refine setIntegral_mono_on hv ((hi.add hconst).integrable.const_mul _) measurableSet_Icc ?_
    intro k hk
    obtain ⟨h1, h2⟩ := he k hk
    exact (pow_le_pow_left₀ h1 h2 2).trans
      (by nlinarith only [mul_nonneg (sq_nonneg C) (sq_nonneg (e k - Y))])
  rw [integral_const_mul, integral_add hi hconst] at hle
  have he2 : window v a b h ^ 2 ≤
      2*C^2 * (window e a b h ^ 2 + (Real.sqrt (b-a) * Y) ^ 2) := by
    rw [window_sq v a b hh, window_sq e a b hh, mul_pow (Real.sqrt (b-a)),
      Real.sq_sqrt (sub_nonneg.mpr hab), ← normalized_length a b hh hab]
    exact (mul_le_mul_of_nonneg_left hle hh.le).trans_eq (by ring)
  have hw := window_nonneg e a b h
  have hz : 0 ≤ Real.sqrt (b-a) * Y := by positivity
  apply (sq_le_sq₀ (window_nonneg _ _ _ _) (by positivity)).mp
  refine he2.trans ?_
  nlinarith only [mul_nonneg (sq_nonneg C)
    (mul_nonneg hw hz), sq_nonneg (C * window e a b h),
    sq_nonneg (C * (Real.sqrt (b-a)*Y))]

/-- A single enlarged interval contains the finitely many rescaled windows. -/
theorem enclose_windows {q : ℕ} (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (L : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ A B D : ℝ, 0 < A ∧ A < B ∧ 0 < D ∧
      ∀ s ∈ scales σ L, s ≤ D ∧ A ≤ a/s ∧ b/s ≤ B := by
  obtain ⟨l, hl, hlo⟩ := Finset.exists_min_image (scales σ L) (fun s => s)
    (scales_nonempty σ L)
  obtain ⟨D, hD, hhi⟩ := Finset.exists_max_image (scales σ L) (fun s => s)
    (scales_nonempty σ L)
  have hl' := scales_pos σ hσ L l hl
  have hD' := scales_pos σ hσ L D hD
  have hb := ha.trans hab
  refine ⟨a / D, b / l, D, by positivity, ?_, hD', ?_⟩
  · exact (div_le_div_of_nonneg_left ha.le hl' (hhi l hl)).trans_lt
      (div_lt_div_of_pos_right hab hl')
  · intro s hs
    exact ⟨hhi s hs, div_le_div_of_nonneg_left ha.le (scales_pos σ hσ L s hs) (hhi s hs),
      div_le_div_of_nonneg_left hb.le hl' (hlo s hs)⟩

theorem window_scale {e : ℝ → ℝ} {a b A B h s D : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hsD : s ≤ D) (hlo : A ≤ a/s) (hhi : b/s ≤ B)
    (hi : IntegrableOn (fun k => e k ^ 2) (Set.Icc (A/h) (B/h))) :
    window e a b (s*h) ≤ Real.sqrt D * window e A B h := by
  have hD := hs.trans_le hsD
  have hw := window_nonneg e A B h
  have hsub : Set.Icc (a/(s*h)) (b/(s*h)) ⊆ Set.Icc (A/h) (B/h) := by
    rw [show a/(s*h) = a/s/h by field_simp, show b/(s*h) = b/s/h by field_simp]
    exact Set.Icc_subset_Icc (div_le_div_of_nonneg_right hlo hh.le)
      (div_le_div_of_nonneg_right hhi hh.le)
  have hle : (∫ k in Set.Icc (a/(s*h)) (b/(s*h)), e k ^ 2) ≤
      ∫ k in Set.Icc (A/h) (B/h), e k ^ 2 :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => hsub hx)
  apply (sq_le_sq₀ (window_nonneg _ _ _ _) (by positivity)).mp
  rw [window_sq e a b (mul_pos hs hh), mul_pow, Real.sq_sqrt hD.le,
    window_sq e A B hh, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hsD hh.le) hle
    (integral_nonneg fun _ => sq_nonneg _) (by positivity)

#print axioms window_nonneg
#print axioms window_sq
#print axioms normalized_length
#print axioms window_sup
#print axioms window_perturbation
#print axioms enclose_windows
#print axioms window_scale

/-- The rescaled test-function forcing. The same V bounds both the H^{1/4}
norm and the L² norm of the test function. -/
theorem forcing_bound {e : ℝ → ℝ} {a b A B h s D C V G : ℝ}
    (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hh : 0 < h) (hs : 0 < s) (hsD : s ≤ D) (hsmall : s*h ≤ 1)
    (hlo : A ≤ a/s) (hhi : b/s ≤ B)
    (hi : IntegrableOn (fun k => e k ^ 2) (Set.Icc (A/h) (B/h)))
    (hg : G ≤ C * Real.sqrt (s*h) * (window e a b (s*h) + V)
      + C * (s*h) ^ (3/4:ℝ) * V) :
    G ≤ C * Real.sqrt D * (Real.sqrt D + 2) *
      (Real.sqrt h * (window e A B h + V)) := by
  have hD := hs.trans_le hsD
  have hw := window_scale hh hs hsD hlo hhi hi
  have hw0 := window_nonneg e A B h
  have hv0 := window_nonneg e a b (s*h)
  have hr : Real.sqrt (s*h) ≤ Real.sqrt D * Real.sqrt h := by
    rw [Real.sqrt_mul hs.le]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsD) (Real.sqrt_nonneg _)
  have hp : (s*h) ^ (3/4:ℝ) ≤ Real.sqrt (s*h) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge (mul_pos hs hh) hsmall (by norm_num)
  have hmix : window e a b (s*h) + V + V ≤
      (Real.sqrt D + 2) * (window e A B h + V) := by
    nlinarith only [hw, hw0, mul_nonneg (Real.sqrt_nonneg D) hV]
  calc
    _ ≤ _ := hg
    _ ≤ C * Real.sqrt (s*h) * (window e a b (s*h) + V)
        + C * Real.sqrt (s*h) * V :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) hV)
    _ = C * Real.sqrt (s*h) * (window e a b (s*h) + V + V) := by ring
    _ ≤ C * (Real.sqrt D * Real.sqrt h) * ((Real.sqrt D + 2) * (window e A B h + V)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr hC) hmix (by positivity) (by positivity)
    _ = _ := by ring

/-- Lines 1305–1316. Substitute the conclusion of Lemma 4.9 with M = 1/2.
In this theorem u and g are fixed families. Uniformity in the choice of
test function requires uniform bounds for the iteration constants. -/
theorem auxiliary_block {q : ℕ} (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j) (L : ℕ)
    (u g : ℝ → Signal) (e : ℝ → ℝ)
    {a b C V d : ℝ} (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hd : 0 < d) (iter : ScaleEstimate σ L u g)
    (hi : ∀ A B : ℝ, IntegrableOn (fun k => e k ^ 2) (Set.Icc A B))
    (hu : ∀ k : ℝ, 0 < k → k < d → ‖u k‖ ≤ C * V)
    (hg : ∀ k : ℝ, 0 < k → k < d →
      ‖g k‖ ≤ C * Real.sqrt k * (window e a b k + V) + C * k ^ (3/4:ℝ) * V) :
    ∃ A B H h₀ : ℝ, 0 < A ∧ A < B ∧ 0 ≤ H ∧ 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ →
        ‖u h‖ ≤ H * Real.sqrt h * (window e A B h + V) := by
  obtain ⟨A, B, D, hA, hAB, hD, enc⟩ := enclose_windows σ hσ L ha hab
  obtain ⟨M, hM, it⟩ := iter
  obtain ⟨N, hN, k₀, hk₀, it'⟩ := it (1/2) (by norm_num)
  let P := C * Real.sqrt D * (Real.sqrt D + 2)
  have hP : 0 ≤ P := by unfold P; positivity
  let S := scales σ L
  have hden : 0 < min d 1 := by positivity
  obtain ⟨E, hE, hsmall⟩ := shrink_scales σ hσ L hden
  refine ⟨A, B, M * (S.card:ℝ) * P + N * C, min k₀ (min d 1 / E),
    hA, hAB, by positivity, by positivity, ?_⟩
  intro h hh hh₀
  obtain ⟨hhk, hhE⟩ := lt_min_iff.mp hh₀
  obtain ⟨r, hr, _, hiter⟩ := it' h hh hhk
  have hscale (s : ℝ) (hs : s ∈ S) : 0 < s*h ∧ s*h < d ∧ s*h < 1 := by
    obtain ⟨hp, hlt, _⟩ := hsmall h hh hhE s hs
    exact ⟨hp, lt_min_iff.mp hlt⟩
  let U := Real.sqrt h * (window e A B h + V)
  have hsum : (∑ s ∈ S, ‖g (s*h)‖) ≤ (S.card:ℝ) * (P * U) := by
    calc
      _ ≤ ∑ _s ∈ S, P * U := by
        refine Finset.sum_le_sum ?_
        intro s hs
        obtain ⟨hp, hlt, hone⟩ := hscale s hs
        obtain ⟨hsD, hlo, hhi⟩ := enc s hs
        exact forcing_bound hC hV hh (scales_pos σ hσ L s hs) hsD hone.le
          hlo hhi (hi _ _) (hg _ hp hlt)
      _ = _ := by simp
  have hw := window_nonneg e A B h
  have hur : ‖u (r*h)‖ ≤ C * (window e A B h + V) :=
    (hu _ (hscale r hr).1 (hscale r hr).2.1).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw) hC)
  rw [← Real.sqrt_eq_rpow] at hiter
  refine hiter.trans ((add_le_add (mul_le_mul_of_nonneg_left hsum hM)
    (mul_le_mul_of_nonneg_left hur (by positivity : 0 ≤ N * Real.sqrt h))).trans_eq ?_)
  unfold U
  ring

/-- The two alternatives at lines 1319–1351. The first is the diagonal
parametrix branch after applying auxiliary_block to v, and the second is
the compact-complement case. X is the value at C₁/h. -/
def BlockInput (e : ℝ → ℝ) (a b h C ε X Y L : ℝ) : Prop :=
  (∃ ev : ℝ → ℝ, ∃ V U : ℝ,
    IntegrableOn (fun k => ev k ^ 2) (Set.Icc (a/h) (b/h)) ∧
    (∀ k ∈ Set.Icc (a/h) (b/h), 0 ≤ ev k ∧ ev k ≤ C * (e k + Y)) ∧
    V ≤ C * X ∧ U ≤ C * Real.sqrt h * (window ev a b h + V) ∧
    L ≤ U + C * h * Y) ∨
  (ε ≤ Y ∧ L ≤ C * h ^ 2)

def blockCost (C ε a b : ℝ) : ℝ :=
  2 * C ^ 2 * (1 + Real.sqrt (b-a)) + C + C/ε

/-- Proposition 4.1 for fixed media and frequency scale. -/
theorem frequency_block {e : ℝ → ℝ} {a b h C ε X Y L : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hab : a ≤ b) (hC : 0 ≤ C) (hε : 0 < ε)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hi : IntegrableOn (fun k => e k ^ 2) (Set.Icc (a/h) (b/h)))
    (input : BlockInput e a b h C ε X Y L) :
    L ≤ blockCost C ε a b * Real.sqrt h * (window e a b h + (X + Y)) := by
  have hw := window_nonneg e a b h
  have hroot := Real.sqrt_nonneg (b-a)
  let Z := window e a b h + (X + Y)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hyz : Y ≤ Z := by unfold Z; linarith only [hx, hw]
  have hhs : h ≤ Real.sqrt h :=
    Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_right hh1 hh.le])
  rcases input with ⟨ev, V, U, hv, he, hV, hU, hL⟩ | ⟨hey, hL⟩
  · have he' := window_perturbation hh hab hC hy hi hv he
    have hmix : window ev a b h + V ≤ 2 * C * (1 + Real.sqrt (b-a)) * Z := by
      unfold Z
      nlinarith only [he', hV, mul_nonneg hC hx, mul_nonneg hC hy,
        mul_nonneg (mul_nonneg hC hroot) hw, mul_nonneg (mul_nonneg hC hroot) hx]
    calc
      _ ≤ _ := hL
      _ ≤ C * Real.sqrt h * (2 * C * (1 + Real.sqrt (b-a)) * Z) +
          C * Real.sqrt h * Z :=
        add_le_add (hU.trans (mul_le_mul_of_nonneg_left hmix (by positivity)))
          (mul_le_mul (mul_le_mul_of_nonneg_left hhs hC) hyz hy (by positivity))
      _ = (2 * C ^ 2 * (1 + Real.sqrt (b-a)) + C) * Real.sqrt h * Z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hC hε.le))
          (Real.sqrt_nonneg _)) hZ
  · have hhs' : h ^ 2 ≤ Real.sqrt h :=
      (show h ^ 2 ≤ h by nlinarith only [mul_le_mul_of_nonneg_right hh1 hh.le]).trans hhs
    have hbound : C/ε ≤ blockCost C ε a b := le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ C * Real.sqrt h := hL.trans (mul_le_mul_of_nonneg_left hhs' hC)
      _ = C/ε * Real.sqrt h * ε := by field_simp
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _))
        (hey.trans hyz) hε.le (by unfold blockCost; positivity)

#print axioms forcing_bound
#print axioms auxiliary_block
#print axioms frequency_block

open Helmholtz.Data in
/-- Uniform statement of Proposition 4.1 with the actual mismatch of two
media. The cutoff op, truncated Sobolev norm X, and negative norm Y
are parameters. Uniform constants in the input must precede the pair of
media and h, exactly as in lines 758–767. -/
theorem block_uniform (S : Set Medium) (F : Forward)
    (op : Medium → Medium → ℝ → Signal) (X : Medium → Medium → ℝ → ℝ)
    (Y : Medium → Medium → ℝ)
    (input : ∃ a b h₀ C C₁ ε : ℝ, 0 < a ∧ a < b ∧ 0 < h₀ ∧ 0 < C ∧
      0 < C₁ ∧ 0 < ε ∧ ∀ n₁ ∈ S, ∀ n₂ ∈ S, ∀ h : ℝ, 0 < h → h < h₀ →
        0 ≤ X n₁ n₂ (C₁/h) ∧ 0 ≤ Y n₁ n₂ ∧
        IntegrableOn (fun k => mismatch F n₁ n₂ k ^ 2) (Set.Icc (a/h) (b/h)) ∧
        BlockInput (mismatch F n₁ n₂) a b h C ε (X n₁ n₂ (C₁/h)) (Y n₁ n₂)
          ‖op n₁ n₂ h‖) :
    ∃ a b h₀ C C₁ : ℝ, 0 < a ∧ a < b ∧ 0 < h₀ ∧ 0 < C ∧ 0 < C₁ ∧
      ∀ n₁ ∈ S, ∀ n₂ ∈ S, ∀ h : ℝ, 0 < h → h < h₀ →
        ‖op n₁ n₂ h‖ ≤ C * Real.sqrt h * window (mismatch F n₁ n₂) a b h +
          C * Real.sqrt h * (X n₁ n₂ (C₁/h) + Y n₁ n₂) := by
  obtain ⟨a, b, h₀, C, C₁, ε, ha, hab, h₀p, hC, hC₁, hε, step⟩ := input
  refine ⟨a, b, min h₀ 1, blockCost C ε a b, C₁, ha, hab, by positivity,
    by unfold blockCost; positivity, hC₁, ?_⟩
  intro n₁ h₁ n₂ h₂ h hh hh'
  obtain ⟨hs, hone⟩ := lt_min_iff.mp hh'
  obtain ⟨hx, hy, hi, assm⟩ := step n₁ h₁ n₂ h₂ h hh hs
  rw [← mul_add]
  exact frequency_block hh hone.le hab.le hC.le hε hx hy hi assm

/-- Square the block estimate for h = 2⁻ʲ to get the recurrence used by
the dyadic argument. W absorbs both the data term and the negative norm. -/
theorem block_to_shell {a b C W X Y h F δ : ℝ} {e : ℝ → ℝ}
    (hh : 0 < h) (hab : a ≤ b) (hC : 0 ≤ C) (hF : 0 ≤ F) (hδ : 0 ≤ δ)
    (hi : IntegrableOn (fun k => e k ^ 2) (Set.Icc (a/h) (b/h)))
    (he : ∀ k ∈ Set.Icc (a/h) (b/h), 0 ≤ e k ∧ e k ≤ δ)
    (hw : Real.sqrt (b-a) * δ + Y ≤ W)
    (hblock : F ≤ C * Real.sqrt h * window e a b h + C * Real.sqrt h * (X + Y)) :
    F ^ 2 ≤ 2 * C ^ 2 * h * (W ^ 2 + X ^ 2) := by
  have hwin := window_sup hh hab hδ hi he
  have hf : F ≤ C * Real.sqrt h * (W + X) := by
    rw [← mul_add] at hblock
    exact hblock.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hwin, hw]) (by positivity))
  refine (pow_le_pow_left₀ hF hf 2).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hh.le]
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg C) hh.le) (sq_nonneg (W-X))]

#print axioms block_uniform
#print axioms block_to_shell

/-- Explicit inputs for one near-diagonal test at a given h. The vector
u s is the scale s*h applied to the *same* test function. The cost bound
must be uniform even if that test function changes with h. -/
structure NearData (e : ℝ → ℝ) (a b h C X Y L : ℝ) where
  ev : ℝ → ℝ
  V : ℝ
  q : ℕ
  n : ℕ
  σ : Fin q → ℝ
  u : ℝ → Signal
  g : ℝ → Signal
  T : ℝ → Fin q → Signal →+ Signal
  R : ℝ → Fin q → Signal →+ Signal
  S : Set Plane
  w : Plane → ℝ
  lo : ℝ
  hi : ℝ
  γ : ℝ
  a₀ : ℝ
  b₀ : ℝ
  D : ℝ
  G : ℝ
  B : ℝ
  E : ℝ
  hV : 0 ≤ V
  hσ : ∀ j, 0 < σ j
  hD : 0 < D
  hG : 0 ≤ G
  hB : 0 ≤ B
  hE : 0 ≤ E
  order : lo ≤ hi
  bounds : ∀ x ∈ S, lo ≤ w x ∧ w x ≤ hi
  gap : hi - lo < (n:ℝ) * γ
  kernel : (∀ s ∈ scales σ n, ∀ j, OrderedKernel S w γ (T s j)) ∨
    (IsClosed S ∧ ContinuousOn w S ∧ ∀ s ∈ scales σ n, ∀ j,
      ∃ P : Signal →L[ℂ] Signal, (∀ x, T s j x = P x) ∧ TensorSupport S w γ P)
  eqn : ∀ s ∈ scales σ n, u s = g s +
    ∑ j : Fin q, (T s j (u (σ j * s)) + R s j (u (σ j * s)))
  hT : ∀ s ∈ scales σ n, ∀ j x, ‖T s j x‖ ≤ B * ‖x‖
  hR : ∀ s ∈ scales σ n, ∀ j x, ‖R s j x‖ ≤ E * Real.sqrt h * ‖x‖
  localScale : ∀ s ∈ scales σ n, s ≤ D ∧ s * h ≤ 1 ∧ a ≤ a₀/s ∧ b₀/s ≤ b
  hu : ∀ s ∈ scales σ n, ‖u s‖ ≤ G * V
  hg : ∀ s ∈ scales σ n,
    ‖g s‖ ≤ G * Real.sqrt (s*h) * (window ev a₀ b₀ (s*h) + V)
      + G * (s*h) ^ (3/4:ℝ) * V
  budget : factor ((q:ℝ)*B) n * (((scales σ n).card:ℝ) *
    (G * Real.sqrt D * (Real.sqrt D + 2)) + q * E * G) ≤ C
  integrable : IntegrableOn (fun k => ev k ^ 2) (Set.Icc (a/h) (b/h))
  comparison : ∀ k ∈ Set.Icc (a/h) (b/h), 0 ≤ ev k ∧ ev k ≤ C * (e k + Y)
  truncation : V ≤ C * X
  separation : L ≤ ‖u 1‖ + C * h * Y

/-- Both integral and distribution kernels give a single weight and a
strict gain for all the operators in the finite tree of rescalings. -/
theorem recursion_support {e : ℝ → ℝ} {a b h C X Y L : ℝ}
    (data : NearData e a b h C X Y L) :
    ∃ (v : Plane → ℝ) (η : ℝ), (∀ x, data.lo ≤ v x ∧ v x ≤ data.hi) ∧
      data.hi - data.lo < (data.n : ℝ) * η ∧
      ∀ s ∈ scales data.σ data.n, ∀ j t f, f ∈ level v t →
        data.T s j f ∈ level v (t - η) := by
  rcases data.kernel with h | ⟨hc,hw,ht⟩
  · refine ⟨extension data.S data.w data.hi, data.γ, ?_, data.gap,
      fun s hs j => kernel_shift (h s hs j) data.hi⟩
    intro x
    by_cases hx : x ∈ data.S
    · simpa [extension, hx] using data.bounds x hx
    · simp [extension, hx, data.order]
  · obtain ⟨v,hv,he,hb⟩ := extend_weight hc hw data.order data.bounds
    have hgap := data.gap
    have hn : (0 : ℝ) < data.n := by
      by_contra! hn'
      have hz : (data.n : ℝ) = 0 := le_antisymm hn' (by positivity)
      rw [hz, zero_mul] at hgap
      linarith only [hgap, data.order]
    rw [mul_comm (data.n : ℝ), ← div_lt_iff₀ hn] at hgap
    obtain ⟨η,hl,hu⟩ := exists_between hgap
    refine ⟨v,η,hb,?_,?_⟩
    · rw [mul_comm (data.n : ℝ)]
      exact (div_lt_iff₀ hn).mp hl
    · intro s hs j t f hf
      obtain ⟨P,hP,hsupp⟩ := ht s hs j
      rw [hP f]
      exact tensor_shift hsupp hv he hu t f hf

#print axioms recursion_support

/-- Obtain the near-diagonal branch from the operator recursion and the
raw forcing estimates. In particular the estimate on u 1 is derived. -/
theorem near_of_recursion {e : ℝ → ℝ} {a b h C X Y L : ℝ}
    (hh : 0 < h) (data : NearData e a b h C X Y L) (ε : ℝ) :
    BlockInput e a b h C ε X Y L := by
  obtain ⟨v,η,bounds,gap,shift⟩ := recursion_support data
  have hB := data.hB
  have hE := data.hE
  have hG := data.hG
  have hV := data.hV
  have hW := window_nonneg data.ev a b h
  have hr : 0 ≤ data.E * Real.sqrt h := by positivity
  obtain ⟨r, hr', _, hiter⟩ := finite_iteration data.σ data.T data.R data.u data.g
    (level v) hB hr (level_top fun x => (bounds x).2)
    (level_bottom fun x => (bounds x).1)
    shift gap data.eqn data.hT data.hR
  let S := scales data.σ data.n
  let P := data.G * Real.sqrt data.D * (Real.sqrt data.D + 2)
  let U := Real.sqrt h * (window data.ev a b h + data.V)
  have hU : 0 ≤ U := by unfold U; positivity
  have hsum : (∑ s ∈ S, ‖data.g s‖) ≤ (S.card:ℝ) * (P * U) := by
    calc
      _ ≤ ∑ _s ∈ S, P * U := by
        refine Finset.sum_le_sum ?_
        intro s hs
        obtain ⟨hsD, hs1, hlo, hhi⟩ := data.localScale s hs
        exact forcing_bound hG hV hh (scales_pos data.σ data.hσ data.n s hs)
          hsD hs1 hlo hhi data.integrable (data.hg s hs)
      _ = _ := by simp
  have hu : ‖data.u r‖ ≤ data.G * (window data.ev a b h + data.V) :=
    (data.hu r hr').trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hW) hG)
  let M := factor ((data.q:ℝ) * data.B) data.n
  have hM : 0 ≤ M := factor_nonneg (by positivity) _
  refine Or.inl ⟨data.ev, data.V, ‖data.u 1‖, data.integrable, data.comparison,
    data.truncation, ?_, data.separation⟩
  calc
    _ ≤ _ := hiter
    _ ≤ M * ((S.card:ℝ) * (P * U)) +
        M * data.q * (data.E * Real.sqrt h) * (data.G * (window data.ev a b h + data.V)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum hM)
        (mul_le_mul_of_nonneg_left hu (by positivity))
    _ = M * ((S.card:ℝ) * P + data.q * data.E * data.G) * U := by unfold U; ring
    _ ≤ C * U := mul_le_mul_of_nonneg_right data.budget hU
    _ = _ := by unfold U; ring

open Helmholtz.Data in
/-- Raw operator version of Proposition 4.1. The actual analytic inputs
are NearData for the diagonal branch, and the a priori high-frequency
bound with separated Y on the compact complement. -/
theorem block_of_recursion (S : Set Medium) (F : Forward)
    (op : Medium → Medium → ℝ → Signal) (X : Medium → Medium → ℝ → ℝ)
    (Y : Medium → Medium → ℝ)
    (input : ∃ a b h₀ C C₁ ε : ℝ, 0 < a ∧ a < b ∧ 0 < h₀ ∧ 0 < C ∧
      0 < C₁ ∧ 0 < ε ∧ ∀ n₁ ∈ S, ∀ n₂ ∈ S, ∀ h : ℝ, 0 < h → h < h₀ →
        0 ≤ X n₁ n₂ (C₁/h) ∧ 0 ≤ Y n₁ n₂ ∧
        IntegrableOn (fun k => mismatch F n₁ n₂ k ^ 2) (Set.Icc (a/h) (b/h)) ∧
        (Nonempty (NearData (mismatch F n₁ n₂) a b h C (X n₁ n₂ (C₁/h)) (Y n₁ n₂)
          ‖op n₁ n₂ h‖) ∨ (ε ≤ Y n₁ n₂ ∧ ‖op n₁ n₂ h‖ ≤ C * h ^ 2))) :
    ∃ a b h₀ C C₁ : ℝ, 0 < a ∧ a < b ∧ 0 < h₀ ∧ 0 < C ∧ 0 < C₁ ∧
      ∀ n₁ ∈ S, ∀ n₂ ∈ S, ∀ h : ℝ, 0 < h → h < h₀ →
        ‖op n₁ n₂ h‖ ≤ C * Real.sqrt h * window (mismatch F n₁ n₂) a b h +
          C * Real.sqrt h * (X n₁ n₂ (C₁/h) + Y n₁ n₂) := by
  obtain ⟨a, b, h₀, C, C₁, ε, ha, hab, h₀p, hC, hC₁, hε, step⟩ := input
  refine block_uniform S F op X Y
    ⟨a, b, h₀, C, C₁, ε, ha, hab, h₀p, hC, hC₁, hε, ?_⟩
  intro n₁ h₁ n₂ h₂ h hh hh'
  obtain ⟨hx, hy, hi, cases'⟩ := step n₁ h₁ n₂ h₂ h hh hh'
  refine ⟨hx, hy, hi, ?_⟩
  rcases cases' with near | far
  · obtain ⟨data⟩ := near
    exact near_of_recursion hh data ε
  · exact Or.inr far

#print axioms near_of_recursion
#print axioms block_of_recursion

end Helmholtz.Nontrapping
end
