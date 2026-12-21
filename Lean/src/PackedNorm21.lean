import MultiplierIdeal21

/-! Exact compact chart tests are admissible uniformly in the two
real components. No common spatial cutoff is assumed for two tests. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000


theorem exact_rep {φ : C(ℂ,ℝ)} {s : Sym} {K : Set PhasePt}
    (hs : Supported M D φ s K) : Represents A p S k (packed A p k φ s) s := by
  refine ⟨φ,K,hs,?_⟩
  rw [sub_self]
  constructor
  · exact fun d => ⟨0,Eventually.of_forall fun n => by simp⟩
  exact fun l d => ⟨0,fun n i j x _ y _ => by simp⟩

theorem packed_test (hA : ZeroEstimate A) (hp : ∀ n, 0 < scale k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) {φ : C(ℂ,ℝ)} {s : Sym} {K : Set PhasePt}
    (hs : Supported M D φ s K) :
    (calculus A p S k).admissible (packed A p k φ s) := by
  refine ⟨?_,s,exact_rep hs⟩
  obtain ⟨C,hC⟩ := hA _ hp hz _ hs.2.2.2.2.2.2.1
  obtain ⟨L,hL⟩ := hA _ hp hz _ hs.2.2.2.2.2.2.2.1
  let U := p.lift.comp (spatial φ)
  let V := (spatial φ).comp p.read
  refine ⟨0,‖U‖ * ((|C| + |L|) * ‖V‖),by positivity,?_⟩
  filter_upwards [hC,hL] with n hn hl
  let F := realOp A (scale k n) (s n).1
  let G := realOp A (scale k n) (s n).2
  have bound : ‖F + Complex.I • G‖ ≤ |C| + |L| := by
    refine (norm_add_le _ _).trans (add_le_add (hn.trans (le_abs_self _)) ?_)
    rw [norm_smul,Complex.norm_I,one_mul]
    exact hl.trans (le_abs_self _)
  simp only [pow_zero,inv_one,mul_one]
  exact (U.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    (((F + Complex.I • G).opNorm_comp_le V).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) (norm_nonneg _))

#print axioms packed_test
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
