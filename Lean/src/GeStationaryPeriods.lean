import GeStationaryEstimate

/-!
Lemma 5.7, lines 1864 and 1884. Classification C.
A fixed smooth periodic weight has a finite Cʳ budget on the
entire arclength line. The budget can be taken before k.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {L : ℝ} {f : ℝ → ℝ}

theorem reduce_period (hL : 0 < L) (t : ℝ) :
    ∃ u ∈ Icc (0:ℝ) L, ∀ g : ℝ → ℝ, Function.Periodic g L → g u = g t := by
  let m : ℤ := ⌊t/L⌋
  let u := t-(m:ℝ)*L
  have hm : (m:ℝ) ≤ t/L := Int.floor_le _
  have hn : t/L < (m:ℝ)+1 := Int.lt_floor_add_one _
  have hu : u ∈ Icc (0:ℝ) L := by
    unfold u
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ hL).mp hm)
    · linarith [(div_lt_iff₀ hL).mp hn]
  refine ⟨u,hu,?_⟩
  intro g hg
  have hv := hg.zsmul m u
  rw [zsmul_eq_mul,show u+(m:ℝ)*L = t by unfold u; ring] at hv
  exact hv.symm

theorem periodic_derivative (hf : Differentiable ℝ f) (hp : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro t
  have hh := (hf (t+L)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const L)
  have he : (f ∘ (fun u : ℝ ↦ u+L)) = f := funext hp
  rw [he,mul_one] at hh
  exact hh.deriv.symm

theorem periodic_control (hL : 0 < L) (r : ℕ)
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f L) :
    ∃ A : ℝ, 0 < A ∧ Controlled r A f := by
  induction r generalizing f with
  | zero =>
    have hk : IsCompact (Icc (0:ℝ) L) := isCompact_Icc
    obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨|M|+1,by positivity,?_⟩
    rw [Controlled]
    refine ⟨hf.continuous,?_⟩
    intro t
    obtain ⟨u,hu,he⟩ := reduce_period hL t
    rw [← he f hp]
    exact (hM _ hu).trans (by linarith [le_abs_self M])
  | succ r ih =>
    have hd := hf.differentiable (by simp)
    have hh : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hf)
    obtain ⟨A,hA,ha⟩ := ih hf hp
    obtain ⟨B,hB,hb⟩ := ih hh (periodic_derivative hd hp)
    refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
    rw [Controlled]
    exact ⟨hd,ha.mono (le_max_left _ _),hb.mono (le_max_right _ _)⟩

#print axioms reduce_period
#print axioms periodic_derivative
#print axioms periodic_control
end Helmholtz.Paper.Stationary
end
