import NextA1Classical

/-! The fixed-scale and family quantifiers in §4.2.
At a prescribed precision only finitely many symbol seminorms are
needed. No assumption of continuity in the scale h is made. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

abbrev Symbol := Pair → ℂ

def InRange (h : ℝ) := 0 < h ∧ h ≤ 1

theorem eventually_range : ∀ᶠ h in 𝓝[>] (0:ℝ), InRange h := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds zero_lt_one)] with h hp hu
  exact ⟨hp,(show h < 1 from hu).le⟩

variable {h C B : ℝ} {n N J : ℕ} {a : Symbol} {S : Set Pair}
  {X Y : Op} {Q : Quantizer} {A : Collection}

theorem InRange.size (r : InRange h) : unit h ≤ 1 :=
  Real.rpow_le_one r.1.le r.2 (by norm_num [rho])

theorem InRange.step (r : InRange h) (j : ℕ) : gap h ^ j ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg (gap_nonneg r.1) _,pow_le_one₀ (gap_nonneg r.1)
    (Real.rpow_le_one r.1.le r.2 (by norm_num))⟩

structure Tested (h : ℝ) (J : ℕ) (C : ℝ) (S : Set Pair) (a : Symbol) : Prop where
  smooth : ContDiff ℝ ∞ a
  support : Function.support a ⊆ S
  jets : ∀ j ≤ J, ∀ z, ‖iteratedFDeriv ℝ j (a ∘ scalePhase h) z‖ ≤ C

theorem Tested.weaken (p : Tested h J C S a) (hj : N ≤ J) (hc : C ≤ B) :
    Tested h N B S a :=
  ⟨p.smooth,p.support,fun j hu z => (p.jets j (hu.trans hj) z).trans hc⟩

theorem tested_zero (h : ℝ) (N : ℕ) (S : Set Pair) (hc : 0 ≤ C) :
    Tested h N C S 0 := by
  refine ⟨contDiff_const,by simp,?_⟩
  intro j hj z
  change ‖iteratedFDeriv ℝ j (fun _ : Pair => (0:ℂ)) z‖ ≤ C
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero] using hc
  | succ j => rw [iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,norm_zero];exact hc

def Approx (Q : Quantizer) (h : ℝ) (n N : ℕ) (C : ℝ) (S : Set Pair) (X : Op) :=
  IsClosed S ∧ ∃ a : Symbol, Tested h N C S a ∧ ‖X-Q h a‖ ≤ C*gap h^n

theorem Approx.change (r : InRange h) (ha : Approx Q h n N C S X)
    (hv : ‖Y-X‖ ≤ B*gap h^n) (hb : 0 ≤ B) : Approx Q h n N (C+B) S Y := by
  obtain ⟨hs,a,ha,hq⟩ := ha
  refine ⟨hs,a,ha.weaken le_rfl (le_add_of_nonneg_right hb),?_⟩
  rw [add_mul,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ X _).trans (add_le_add hv hq)

/-- Linearity for finite symbols. A left quantizer can be extended
linearly outside its class of bounded symbols without affecting
any formula below. Only finite sums of bounded symbols occur. -/
def PolynomialRule (Q : Quantizer) :=
  ∀ h > 0, ∀ n : ℕ, ∀ a : ℕ → Symbol,
    Q h (fun z => ∑ i ∈ Finset.range n, gap h^i • a i z) =
      ∑ i ∈ Finset.range n, gap h^i • Q h (a i)

theorem PolynomialRule.zero (p : PolynomialRule Q) (hh : 0 < h) : Q h 0 = 0 := by
  change Q h (fun _ => 0) = 0
  simpa using p h hh 0 (fun _ => 0)

def polynomial (h : ℝ) (n : ℕ) (a : ℕ → Symbol) : Symbol :=
  fun z => ∑ i ∈ Finset.range n, gap h^i • a i z

theorem tested_polynomial (r : InRange h) {a : ℕ → Symbol}
    (ha : ∀ i < n, Tested h N C S (a i)) :
    Tested h N ((n:ℝ)*C) S (polynomial h n a) := by
  refine ⟨ContDiff.sum (fun i hi => (ha i (Finset.mem_range.mp hi)).smooth.const_smul _),
    ?_,?_⟩
  · intro z hz
    by_contra hn
    refine hz (Finset.sum_eq_zero ?_)
    intro i hi
    have hx : a i z = 0 := by
      by_contra he
      exact hn ((ha i (Finset.mem_range.mp hi)).support he)
    rw [hx,smul_zero]
  intro j hj z
  let f := fun i => (gap h^i) • (a i ∘ scalePhase h)
  have hd (i : ℕ) (hi : i ∈ Finset.range n) :
      ContDiffAt ℝ j (a i ∘ scalePhase h) z :=
    (contDiff_infty.mp ((ha i (Finset.mem_range.mp hi)).smooth.comp
      (scalePhase h).contDiff) j).contDiffAt
  have hu : ∀ i ∈ Finset.range n, ContDiffAt ℝ j (f i) z :=
    fun i hi => (hd i hi).const_smul (gap h^i)
  change ‖iteratedFDeriv ℝ j (fun y => ∑ i ∈ Finset.range n, f i y) z‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply hu]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range n, C := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show f i = (gap h^i) • (a i ∘ scalePhase h) from rfl,
        iteratedFDeriv_const_smul_apply (hd _ hi),norm_smul,Real.norm_of_nonneg (r.step i).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (r.step i).2).trans
        ((ha i (Finset.mem_range.mp hi)).jets j hj z)
    _ = _ := by simp [nsmul_eq_mul]

def Approximates (Q : Quantizer) (A : Collection) :=
  ∀ n N, ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ X S, A h X S → Approx Q h n N C S X

theorem approximate (p : PolynomialRule Q) (ha : Expands Q A) : Approximates Q A := by
  intro n N
  obtain ⟨C,hC,h⟩ := ha n N
  refine ⟨(n:ℝ)*C+C,by positivity,?_⟩
  filter_upwards [eventually_range,h] with h r hs X S hX
  obtain ⟨hcl,a,ha,he⟩ := hs X S hX
  have ht : ∀ i < n, Tested h N C S (a i) := fun i hi =>
    ⟨(ha i hi).1,(ha i hi).2.1,(ha i hi).2.2⟩
  refine ⟨hcl,polynomial h n a,(tested_polynomial r ht).weaken le_rfl
    (le_add_of_nonneg_right hC.le),?_⟩
  unfold polynomial
  rw [p h r.1]
  exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
    (r.step _).1)

end Helmholtz.StaticConstruction.Standard.Fixed
end
