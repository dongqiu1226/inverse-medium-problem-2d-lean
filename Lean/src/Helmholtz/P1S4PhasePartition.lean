import Helmholtz.P1S4TimeSymbol

/-! Lemma 4.2, C. Finite smooth boxes on the actual phase
space. An ordered product gives an exact sum of one on the
compact target, without division by a vanishing denominator. -/
noncomputable section
open Set Filter Topology Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Principal
open scoped ContDiff
namespace Helmholtz.P1S4Test

def seed (r : ℝ) (x z : Pair) :=
  Real.smoothTransition ((r^2 - lengthSq (z-x))/(r^2/2))

theorem seed_smooth (r : ℝ) (x : Pair) : ContDiff ℝ ∞ (seed r x) := by
  have hf : ContDiff ℝ ∞ (fun z : Pair => z-x) := contDiff_id.sub contDiff_const
  exact (Real.smoothTransition.contDiff (n:=⊤)).comp
    ((contDiff_const.sub ((hf.fst.norm_sq ℝ).add (hf.snd.norm_sq ℝ))).div_const _)

variable {x z : Pair} {r : ℝ}

theorem seed_core (hr : 0 < r) (hz : ‖z-x‖ < r/2) : seed r x z = 1 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity : 0 < r^2/2)]
  linarith [upper (z-x)]

theorem seed_support (hr : 0 < r) (hz : seed r x z ≠ 0) : ‖z-x‖ < r := by
  apply compact_radius hr.le
  by_contra! he
  exact hz (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity)))

variable {j : ℕ}
def block (x : Fin j → Pair) (r : ℝ) (i : Fin j) (p : Pair) :=
  seed r (x i) p * ∏ k : Fin j with k < i, (1-seed r (x k) p)

theorem smooth_factor (x : Fin j → Pair) (r : ℝ) (s : Finset (Fin j)) :
    ContDiff ℝ ∞ (fun p => ∏ k ∈ s, (1-seed r (x k) p)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (contDiff_const.sub (seed_smooth _ _)).mul ih

theorem block_smooth (x : Fin j → Pair) (r : ℝ) (i : Fin j) :
    ContDiff ℝ ∞ (block x r i) :=
  (seed_smooth _ _).mul (smooth_factor _ _ _)

theorem block_support {x : Fin j → Pair} {i : Fin j}
    (hr : 0 < r) (hz : block x r i z ≠ 0) :
    ‖z-x i‖ < r :=
  seed_support hr (left_ne_zero_of_mul hz)

theorem block_sum {x : Fin j → Pair} (hr : 0 < r)
    (hz : ∃ i, ‖z-x i‖ < r/2) : ∑ i, block x r i z = 1 := by
  obtain ⟨i,hi⟩ := hz
  have he : ∏ k, (1-seed r (x k) z) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [seed_core hr hi,sub_self])
  rw [Finset.prod_one_sub_ordered Finset.univ (fun k => seed r (x k) z)] at he
  exact (sub_eq_zero.mp he).symm

theorem finite_partition {K : Set Pair} (hK : IsCompact K) (hr : 0 < r) :
    ∃ (j : ℕ) (x : Fin j → Pair) (b : Fin j → Pair → ℝ),
      (∀ i, x i ∈ K) ∧ (∀ i, ContDiff ℝ ∞ (b i)) ∧
      (∀ i z, b i z ≠ 0 → ‖z-x i‖ < r) ∧ (∀ z ∈ K, ∑ i, b i z = 1) := by
  obtain ⟨S,hS,hf,hu⟩ := hK.finite_cover_balls (half_pos hr)
  let := hf.fintype
  let e := Fintype.equivFin S
  let y := fun i => (e.symm i).val
  refine ⟨_,y,block y r,fun i => hS (e.symm i).property,block_smooth y r,
    fun i z h => block_support hr h,?_⟩
  intro z hz
  obtain ⟨p,hp,hz'⟩ := mem_iUnion₂.mp (hu hz)
  apply block_sum hr
  refine ⟨e ⟨p,hp⟩,?_⟩
  simpa only [y,Equiv.symm_apply_apply,mem_ball,dist_eq_norm] using hz'

#print axioms seed_smooth
#print axioms seed_core
#print axioms seed_support
#print axioms smooth_factor
#print axioms block_smooth
#print axioms block_support
#print axioms block_sum
#print axioms finite_partition
end Helmholtz.P1S4Test
end

/-! Lemma 4.2, C. The finite phase decomposition is exact at the
operator level for every positive semiclassical parameter. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff
namespace Helmholtz.P1S4Test

variable {R h : ℝ} {a b : Pair → ℝ}

theorem Limited.zero (R : ℝ) : Limited R 0 :=
  ⟨contDiff_const,fun _ _ => rfl⟩

theorem Limited.add (ha : Limited R a) (hb : Limited R b) : Limited R (a+b) :=
  ⟨ha.smooth.add hb.smooth,fun z hz => by rw [Pi.add_apply,ha.vanish z hz,hb.vanish z hz,add_zero]⟩

theorem Limited.mul (ha : Limited R a) (hb : ContDiff ℝ ∞ b) : Limited R (a*b) :=
  ⟨ha.smooth.mul hb,fun z hz => by rw [Pi.mul_apply,ha.vanish z hz,zero_mul]⟩

theorem action_zero (hh : 0 < h) : action h 0 = 0 := by
  simpa only [sub_self] using action_sub hh (Limited.zero 1) (Limited.zero 1)

theorem action_add (hh : 0 < h) (ha : Limited R a) (hb : Limited R b) :
    action h (a+b) = action h a + action h b := by
  have h₁ := action_sub hh (ha.add hb) hb
  rw [add_sub_cancel_right] at h₁
  exact (sub_eq_iff_eq_add.mp h₁.symm)

theorem action_sum {j : ℕ} {a : Fin j → Pair → ℝ} (hh : 0 < h)
    (ha : ∀ i, Limited R (a i)) (s : Finset (Fin j)) :
    Limited R (∑ i ∈ s, a i) ∧ action h (∑ i ∈ s, a i) = ∑ i ∈ s, action h (a i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨Limited.zero _,action_zero hh⟩
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk,Finset.sum_insert hk,action_add hh (ha k) ih.1,ih.2]
    exact ⟨(ha k).add ih.1,rfl⟩

theorem partition_operator {K : Set Pair} (hK : IsCompact K)
    (ha : ContDiff ℝ ∞ a) (hk : ∀ z, a z ≠ 0 → z ∈ K)
    {d : ℝ} (hd : 0 < d) :
    ∃ (j : ℕ) (x : Fin j → Pair) (b : Fin j → Pair → ℝ),
      (∀ i, x i ∈ K) ∧ (∀ i, ContDiff ℝ ∞ (b i)) ∧
      (∀ i z, b i z ≠ 0 → ‖z-x i‖ ≤ d^2) ∧
      ∀ h, 0 < h → ∑ i, action h (b i) = action h a := by
  obtain ⟨j,x,e,hx,he,hs,hu⟩ := finite_partition hK (sq_pos_of_pos hd)
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have h₀ : Limited R a := ⟨ha,fun z hz => by
    by_contra hn
    exact hz.not_ge (hR z (hk z hn))⟩
  let b := fun i => a * e i
  have hb : ∀ i, Limited R (b i) := fun i => h₀.mul (he i)
  refine ⟨j,x,b,hx,fun i => (hb i).smooth,
    fun i z h => (hs i z (right_ne_zero_of_mul h)).le,?_⟩
  have heq : ∑ i, b i = a := by
    funext z
    simp only [b,Finset.sum_apply,Pi.mul_apply,← Finset.mul_sum]
    by_cases hz : a z = 0
    · rw [hz,zero_mul]
    rw [hu _ (hk z hz),mul_one]
  intro h hh
  rw [← (action_sum hh hb Finset.univ).2,heq]

#print axioms Limited.zero
#print axioms Limited.add
#print axioms Limited.mul
#print axioms action_zero
#print axioms action_add
#print axioms action_sum
#print axioms partition_operator
end Helmholtz.P1S4Test
end
