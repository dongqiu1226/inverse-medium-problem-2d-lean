import RayWeakRecovery

/-!
Lemma 5.5, lines 1659–1674. Classification C.
Uniform normal estimates and finite tests on the compact set of possible
limits. Neither a uniform inverse nor convergence of the forward data on
all normalized samples is assumed.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data MeasureTheory Set Filter
open scoped Topology

/-- Strong continuity on a compact parameter space suffices. Compactness
in operator norm would be a stronger input. -/
theorem strong_bound {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (T : A → State →L[ℝ] State) (ht : ∀ v, Continuous (fun a => T a v)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a v, ‖T a v‖ ≤ L * ‖v‖ := by
  have hpt (v : State) : ∃ B : ℝ, ∀ a, ‖T a v‖ ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (ht v).continuousOn
    exact ⟨B,fun a => hB a (mem_univ _)⟩
  obtain ⟨B,hB⟩ := banach_steinhaus hpt
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro a v
  exact ((T a).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((hB a).trans (le_abs_self _)) (norm_nonneg _))

/-- R is the signed quadratic remainder in H⁻¹ coordinates. L represents
multiplication by n^(1/4) in the negative half-order coordinates. -/
def NormalDecomposition {A : Type*} {b : ℝ} (F : A → Medium)
    (J : Medium → Contrast → InData b) (L R : A → State →L[ℝ] State) : Prop :=
  ∀ a, ∀ v : Contrast, Supported v → ∃ w : Contrast,
    (∀ᵐ x ∂(volume : Measure Plane), w x =
      (Real.sqrt (Real.sqrt ((F a).n x)))⁻¹ * v x) ∧
    Integrable (riesz w) volume ∧ half v = L a (half w) ∧
    ‖J (F a) v‖^2 = 2 * (∫ ξ, riesz w ξ) + inner ℝ (R a (down v)) (down v)

theorem simultaneous_compact_estimate {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {b : ℝ} {F : A → Medium} {J : Medium → Contrast → InData b}
    {L R : A → State →L[ℝ] State}
    (hl : ∀ v, Continuous (fun a => L a v))
    (hr : ∀ v, Continuous (fun a => R a v))
    (hn : NormalDecomposition F J L R) :
    ∃ C : ℝ, 0 < C ∧ ∀ a, ∀ v : Contrast, Supported v →
      negativeHalf v ^ 2 ≤ C * (‖J (F a) v‖^2 + ‖down v‖^2) := by
  obtain ⟨B,hB,hL⟩ := strong_bound L hl
  obtain ⟨K,hK,hR⟩ := strong_bound R hr
  refine ⟨(B^2+1)*(K+1),by positivity,?_⟩
  intro a v hv
  obtain ⟨w,_,hi,hw,he⟩ := hn a v hv
  have hm : negativeHalf v ≤ B * negativeHalf w := by
    rw [← half_norm,← half_norm,hw]
    exact hL a _
  refine compact_estimate hB hK hi hm he ?_
  rw [pow_two,← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hR a _) (norm_nonneg _))

/-- Strong continuity of the normal images of smooth tests controls the
forward test norms through the diagonal identity. -/
theorem test_bound {A : Type*} [TopologicalSpace A] [CompactSpace A] {b r : ℝ}
    {F : A → Medium} {J : Medium → Contrast → InData b} {N : A → Test r → State}
    (hc : ∀ i, Continuous (fun a => N a i))
    (hd : ∀ a, ∀ i : Test r, inner ℝ (down i.val) (N a i) = ‖J (F a) i.val‖^2) :
    ∀ i : Test r, ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖J (F a) i.val‖ ≤ B := by
  intro i
  have h : Continuous (fun a => inner ℝ (down i.val) (N a i)) :=
    continuous_const.inner (hc i)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine ⟨|B|+1,by positivity,?_⟩
  intro a
  have hb := hB a (mem_univ _)
  rw [hd a i,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith [le_abs_self B,sq_nonneg (‖J (F a) i.val‖ - 1)]

/-- On the closed part of the normalized limit set away from zero,
finitely many actual tests suffice. The constant is a sum of explicit
test costs. The finite set is selected before the medium and sample. -/
theorem finite_detection {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {r : ℝ} {E : Plane → Probe} (he : CutoffTests E)
    {N : A → Test r → State} (hc : ∀ i, Continuous (fun a => N a i))
    (hzero : ∀ a, ∀ z ∈ Limits, (∀ i, inner ℝ z (N a i) = 0) → z = 0)
    (K : Test r → ℝ) (hk : ∀ i, 0 ≤ K i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∃ I : Finset (Test r), ∀ a, ∀ z ∈ Limits,
      δ ≤ ‖z‖ → ∀ y : ℝ, 0 ≤ y →
      (∀ i ∈ I, |inner ℝ z (N a i)| ≤ K i * y) → 1 ≤ B*y := by
  classical
  letI : CompactSpace Limits := isCompact_iff_compactSpace.mp (compact_limits he)
  let W := {x : A × Limits | δ ≤ ‖x.2.val‖}
  let Label := {p : Test r × ℝ // 0 < p.2}
  let U := fun p : Label => {x : A × Limits |
    p.val.2 < |inner ℝ x.2.val (N x.1 p.val.1)|}
  have hz : Continuous (fun x : A × Limits => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hw : IsCompact W := (isClosed_le continuous_const hz.norm).isCompact
  have ho (p : Label) : IsOpen (U p) :=
    isOpen_lt continuous_const ((hz.inner ((hc p.val.1).comp continuous_fst)).abs)
  have hcov : W ⊆ ⋃ p : Label, U p := by
    intro x hx
    have hn : ∃ i, inner ℝ x.2.val (N x.1 i) ≠ 0 := by
      by_contra! hall
      have hx' : δ ≤ ‖x.2.val‖ := hx
      rw [hzero x.1 _ x.2.property hall,norm_zero] at hx'
      exact hδ.not_ge hx'
    obtain ⟨i,hi⟩ := hn
    have hp := abs_pos.mpr hi
    exact mem_iUnion.mpr ⟨⟨(i,|inner ℝ x.2.val (N x.1 i)|/2),half_pos hp⟩,half_lt_self hp⟩
  obtain ⟨T,hT⟩ := hw.elim_finite_subcover U ho hcov
  let cost := fun p : Label => K p.val.1 / p.val.2
  have hcost (p : Label) : 0 ≤ cost p := div_nonneg (hk _) p.property.le
  have hsum : 0 ≤ ∑ p ∈ T, cost p := Finset.sum_nonneg fun p _ => hcost p
  refine ⟨(∑ p ∈ T, cost p)+1,by positivity,T.image (fun p => p.val.1),?_⟩
  intro a z hz' hnorm y hy hdom
  let x : A × Limits := (a,⟨z,hz'⟩)
  have hx : x ∈ W := hnorm
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hT hx)
  obtain ⟨hpT,hval⟩ := mem_iUnion.mp hp
  have hlo : p.val.2 < |inner ℝ z (N a p.val.1)| := hval
  have hh := hlo.le.trans (hdom _ (Finset.mem_image_of_mem _ hpT))
  have hu : 1 ≤ cost p * y := by
    unfold cost
    rwa [div_mul_eq_mul_div,le_div_iff₀ p.property,one_mul]
  have hle : cost p ≤ ∑ i ∈ T, cost i :=
    Finset.single_le_sum (fun i _ => hcost i) hpT
  exact hu.trans (mul_le_mul_of_nonneg_right (hle.trans
    (le_add_of_nonneg_right zero_le_one)) hy)

theorem absorb_small {C p q d : ℝ} (hC : 0 < C) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hpre : p^2 ≤ C * (q^2+d^2)) (hs : (C+1)*d ≤ p) :
    p ≤ (2*C+1)*q := by
  have h₁ : 4*C*d^2 ≤ p^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs 2)
    nlinarith only [sq_nonneg ((C-1)*d)]
  have h₂ : p^2 ≤ ((2*C+1)*q)^2 := by
    nlinarith only [h₁,hpre,sq_nonneg (C*q),mul_nonneg hC.le (sq_nonneg q),sq_nonneg q]
  nlinarith only [h₂,show 0 ≤ (2*C+1)*q by positivity]

#print axioms strong_bound
#print axioms simultaneous_compact_estimate
#print axioms test_bound
#print axioms finite_detection
#print axioms absorb_small
end Helmholtz.Interfaces.RayCompactness
end
