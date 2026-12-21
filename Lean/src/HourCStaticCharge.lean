import HourCStaticPrincipal

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


/-!
Higher coefficients are differential polynomials in the jets of
the medium and the tests. Each monomial of positive spatial degree
contains a spatial derivative. For a fixed unscaled test, a single
spatial derivative costs the dilation factor. A derivative of any
positive order of the dilated metric has the same gain.
-/
inductive Charge (m : ℝ → Plane → ℝ) (h : ℝ) (J : ℕ) : ℝ → Prop where
  | test : Charge m h J (unit h)
  | metric {j : ℕ} (hj : 1 ≤ j) (hu : j ≤ J) (x : Plane) :
      Charge m h J ‖iteratedFDeriv ℝ j (P1S4Local.zoom (m h) 0 (unit h)) x‖
  | mul {r s : ℝ} (hr : Charge m h J r) (hs : Charge m h J s) : Charge m h J (r*s)

theorem unit_pos (hh : 0 < h) : 0 < unit h := by unfold unit; positivity

theorem unit_small {C : ℝ} : ∀ᶠ h in 𝓝[>] (0:ℝ), C*unit h ≤ 1 := by
  have hr : 0 < rho := by unfold rho; norm_num
  have hc : Continuous (fun h : ℝ => C*unit h) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hr.le))
  have h0 : C*unit 0 < 1 := by rw [unit,Real.zero_rpow hr.ne',mul_zero];norm_num
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hc.continuousAt.eventually (Iio_mem_nhds h0))] with h hh
  exact (show C*unit h < 1 from hh).le

theorem UniformMetric.finite_jets (g : UniformMetric m) (J : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x,
      ‖iteratedFDeriv ℝ j (P1S4Local.zoom (m h) 0 (unit h)) x‖ ≤ C*unit h := by
  induction J with
  | zero =>
    refine ⟨1,le_rfl,Eventually.of_forall ?_⟩
    intro h j hj hu
    omega
  | succ J ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,k⟩ := g.derivatives (J+1) (by omega)
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    filter_upwards [h,k,self_mem_nhdsWithin] with h hh hk hp j hj hu x
    have hL := (unit_pos (show 0 < h from hp)).le
    rcases Nat.eq_or_lt_of_le hu with rfl|h'
    · exact (hk x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
    exact (hh j hj (Nat.le_of_lt_succ h') x).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hL)

theorem UniformMetric.charge (g : UniformMetric m) (J : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r : ℝ, Charge m h J r → 0 ≤ r ∧ r ≤ C*unit h := by
  obtain ⟨C,hC,h⟩ := g.finite_jets J
  refine ⟨C,hC,?_⟩
  filter_upwards [h,unit_small (C:=C),self_mem_nhdsWithin] with h hh hu hp r hr
  induction hr with
  | test =>
    have ht := (unit_pos (show 0 < h from hp)).le
    exact ⟨ht,le_mul_of_one_le_left ht hC⟩
  | metric hj hv x => exact ⟨norm_nonneg _,hh _ hj hv x⟩
  | mul _ _ ih ik =>
    exact ⟨mul_nonneg ih.1 ik.1,(mul_le_of_le_one_right ih.1 (ik.2.trans hu)).trans ih.2⟩

/-- The operator seminorm bound of the usual CV estimate applied
to sums of contractions of positive spatial degree. -/
def Charged (m : ℝ → Plane → ℝ) (h : ℝ) (J : ℕ) (C : ℝ) (X : Op) :=
  ∀ r : ℝ, (∀ y, Charge m h J y → y ≤ r) → ‖X‖ ≤ C*r

def corrections (h : ℝ) (X : ℕ → Op) :=
  ∑ j ∈ Finset.range 40, P1S4Moving.gap h^(j+2) • X j

theorem sum_corrections {J : ℕ} {C D : ℝ} (hc : 0 ≤ C) (hd : 1 ≤ D)
    (hh : 0 < h) (hu : h ≤ 1)
    (hJ : ∀ y, Charge m h J y → 0 ≤ y ∧ y ≤ D*unit h)
    {X : ℕ → Op} (hx : ∀ j < 40, Charged m h J C (X j)) :
    ‖corrections h X‖ ≤ 40*C*D*unit h*P1S4Moving.gap h^2 := by
  have hd' : 0 ≤ D := zero_le_one.trans hd
  have hg : P1S4Moving.gap h ≤ 1 :=
    Real.rpow_le_one hh.le hu (by norm_num : (0:ℝ) ≤ 1-39/40)
  have hl := unit_pos hh
  unfold corrections
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range 40, P1S4Moving.gap h^2 * (C*(D*unit h)) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (gap_nonneg hh) _)]
      exact mul_le_mul (pow_le_pow_of_le_one (gap_nonneg hh) hg (by omega))
        (hx j (Finset.mem_range.mp hj) _ (fun y hy => (hJ y hy).2)) (norm_nonneg _)
        (sq_nonneg _)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];push_cast;ring

theorem tail_gain (hh : 0 < h) (hu : h ≤ 1) {C : ℝ} (hc : 0 ≤ C) :
    C * P1S4Moving.gap h^42 ≤ C * unit h * P1S4Moving.gap h^2 := by
  have hg : P1S4Moving.gap h ≤ 1 :=
    Real.rpow_le_one hh.le hu (by norm_num : (0:ℝ) ≤ 1-39/40)
  have ht : h ≤ unit h := by
    conv_lhs => rw [← unit_gain hh]
    exact mul_le_of_le_one_right (unit_pos hh).le hg
  rw [show (42:ℕ) = 40+2 by decide,pow_add,gain_forty hh,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc) (sq_nonneg _)

#print axioms UniformMetric.charge
#print axioms sum_corrections
#print axioms tail_gain
end Helmholtz.StaticConstruction
end
