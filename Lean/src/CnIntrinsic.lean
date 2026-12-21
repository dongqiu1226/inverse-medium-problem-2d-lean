import CnGrafTheorem

/-!
Lemma 3.2, lines 625–632. Formulate the estimate for every L² representative.
The norm and the test conditions do not use a trace or a choice of point values
on the boundary. The jet witnesses in Space represent the restricted derivatives.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


def SameDisk (r : ℝ) (u v : Field) : Prop :=
  ∀ᵐ x : Plane, ‖x‖ < r → u x = v x

def WeakTwo (r : ℝ) (u : Field) (M : ℝ) : Prop :=
  MemLp u 2 (volume.restrict (ball r)) ∧ ∃ D : FirstJet, ∃ Q : SecondJet,
    (∀ i, WeakPartial r i u (D i)) ∧
    (∀ i j, WeakPartial r j (D i) (Q i j)) ∧ jetNorm r u D Q ≤ M

variable {r R M : ℝ} {u v w : Field} {n : Medium} {z : ℂ}

theorem SameDisk.restricted (h : SameDisk r u v) :
    u =ᵐ[volume.restrict (ball r)] v := by
  filter_upwards [ae_restrict_mem (show MeasurableSet (ball r) from measurableSet_ball),
    ae_restrict_of_ae h] with x hx hy
  exact hy (mem_ball.mp hx)

theorem SameDisk.symm (h : SameDisk r u v) : SameDisk r v u := by
  filter_upwards [h] with x hx hr
  exact (hx hr).symm

theorem SameDisk.error (h : SameDisk R u v) (hr : r ≤ R) (w : Field) :
    SameDisk r (u-w) (v-w) := by
  filter_upwards [h] with x hx he
  rw [Pi.sub_apply,Pi.sub_apply,hx (he.trans_le hr)]

theorem SameDisk.norm (h : SameDisk r u v) : diskNorm r u = diskNorm r v := by
  unfold diskNorm
  congr 1
  apply integral_congr_ae
  filter_upwards [h.restricted] with x hx
  rw [hx]

theorem zeroTest.change (h : zeroTest u) (he : u =ᵐ[volume] v) : zeroTest v :=
  ⟨h.1.congr he,(integral_congr_ae he).symm.trans h.2⟩

theorem Here.dx_zero {φ : Field} (h : Here r φ) {x : Plane} (hx : r ≤ ‖x‖)
    (i : Fin 2) : dx i φ x = 0 := by
  have he : φ =ᶠ[𝓝 x] fun _ ↦ (0:ℂ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
      (show x ∈ (tsupport φ)ᶜ from fun hh ↦ hx.not_gt (mem_ball.mp (h.2.2 hh)))]
      with y hy
    exact not_not.mp fun hv ↦ hy (subset_tsupport φ hv)
  simp [dx,he.fderiv_eq]

theorem WeakPartial.change {i : Fin 2} (hd : WeakPartial r i u w)
    (h : SameDisk r u v) : WeakPartial r i v w := by
  intro φ hφ
  apply (hd _ hφ).change
  filter_upwards [h] with x hx
  rcases lt_or_ge ‖x‖ r with hh|hh
  · rw [hx hh]
  · rw [hφ.dx_zero hh,mul_zero,mul_zero]

theorem LocalEquation.change (hu : LocalEquation r n z u) (h : SameDisk r u v) :
    LocalEquation r n z v := by
  intro φ hφ
  apply (hu _ hφ).change
  filter_upwards [h] with x hx
  rcases lt_or_ge ‖x‖ r with hh|hh
  · rw [hx hh]
  · obtain ⟨h₁,h₂⟩ := vanishing_test hφ hh
    simp [h₁,h₂]

theorem WeakTwo.change (hu : WeakTwo r u M) (h : SameDisk r u v) :
    WeakTwo r v M := by
  obtain ⟨hc,D,Q,hD,hQ,he⟩ := hu
  refine ⟨hc.ae_eq h.restricted,D,Q,fun i ↦ (hD i).change h,hQ,?_⟩
  rwa [jetNorm,← h.norm]

theorem Htwo.weak (h : Htwo r u M) : WeakTwo r u M := by
  refine ⟨?_,h.2⟩
  apply (memLp_indicator_iff_restrict
    (show MeasurableSet (ball r) from measurableSet_ball)).mp
  exact Helmholtz.WaveWindow.FirstWave.CommonDisk.local_mem h.1 r

theorem WeakTwo.continuous_rep (h : WeakTwo r u M) (hc : Continuous v)
    (he : SameDisk r u v) : Htwo r v M :=
  ⟨hc,(h.change he).2⟩

#print axioms SameDisk.restricted
#print axioms SameDisk.symm
#print axioms SameDisk.error
#print axioms SameDisk.norm
#print axioms zeroTest.change
#print axioms Here.dx_zero
#print axioms WeakPartial.change
#print axioms LocalEquation.change
#print axioms WeakTwo.change
#print axioms Htwo.weak
#print axioms WeakTwo.continuous_rep

end Helmholtz.Direct.Comparison
end
