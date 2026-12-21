import Helmholtz.P1S6Conservation

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform admissibility on a slightly larger parameter interval from the strict background margin and compact support. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology

structure Background : Prop where
  range : ∀ z, 1/2 < 1+M.r z ∧ 1+M.r z ≤ 1
  radial : ∀ z, 3/2 ≤ 2*(1+M.r z) + inner ℝ z (riesz E (fderiv ℝ M.r z))
  inside : ∀ z ∈ tsupport M.χ, ‖z‖ ≤ 1/2 ∧ M.r z < 0

omit [FiniteDimensional ℝ E] in
theorem q_locally_zero {z : E} (hz : z ∉ tsupport M.χ) (N : ℝ) :
    M.Q N z = 0 ∧ fderiv ℝ (M.Q N) z = 0 := by
  have he : M.Q N =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    unfold Q ripple
    rw [hy,Pi.zero_apply,zero_mul]
  exact ⟨he.eq_of_nhds, ((hasFDerivAt_const 0 z).congr_of_eventuallyEq he).fderiv⟩

theorem margin (bg : M.Background) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z ∈ tsupport M.χ,
      1/2 + δ ≤ 1 + M.r z ∧ 1 + M.r z ≤ 1 - δ := by
  let f (z : E) := min (1/2 + M.r z) (-M.r z)
  have hc : Continuous f := (continuous_const.add M.sr.continuous).min M.sr.continuous.neg
  by_cases h : (tsupport M.χ).Nonempty
  · obtain ⟨x,hx,hf⟩ := M.cc.exists_isMinOn h hc.continuousOn
    have hp : 0 < f x := lt_min (by linarith [(bg.range x).1]) (neg_pos.mpr (bg.inside x hx).2)
    refine ⟨min 1 (f x),lt_min zero_lt_one hp,min_le_left _ _,fun z hz => ?_⟩
    have hh : min 1 (f x) ≤ f z := (min_le_right _ _).trans (hf hz)
    obtain ⟨ha,hb⟩ := le_min_iff.mp hh
    constructor <;> linarith
  exact ⟨1,zero_lt_one,le_rfl,fun z hz => False.elim (h ⟨z,hz⟩)⟩

theorem slab_small {C δ N b : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hn : 1 ≤ N)
    (hs : 16*C/δ ≤ N) (hb : |b| ≤ 2*(N^3)⁻¹) :
    |b| * (C*N) ≤ δ/8 := by
  have hp := zero_lt_one.trans_le hn
  have h := (div_le_iff₀ hδ).mp hs
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ C*N)).trans ?_
  rw [mul_assoc,inv_mul_eq_div]
  have hh : 16*C ≤ N^2*δ :=
    h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hn (by norm_num)) hδ.le)
  have h' := mul_le_mul_of_nonneg_right hh hp.le
  field_simp
  nlinarith

#print axioms q_locally_zero
#print axioms margin
#print axioms slab_small
end Model
end Helmholtz.Instability.P1Flow

