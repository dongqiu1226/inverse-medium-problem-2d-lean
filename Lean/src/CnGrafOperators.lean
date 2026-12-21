import CnWeakInterior
import CoPhysicalSource

/-!
Lemmas 2.2, 3.2 and Proposition 3.3 share exactly the same continuous fields
and the same normalized Herglotz integral. FreeGreen is a fixed frequency
free fundamental-solution identity for general compact L² data. Herglotz
states only the free equation and continuity. No comparison or approximation
bound is assumed in either identity.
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


def FreeGreen (H : Profile) : Prop :=
  ∀ k : ℝ, 0 < k → ∀ S : Field, MemLp S 2 volume → HasCompactSupport S →
    Continuous (freeField H k S) ∧ rawForced k 1 (freeField H k S) S ∧
      radiates (1/k) (freeField H k S)

def Herglotz : Prop :=
  ∀ k : ℝ, 0 < k → ∀ g : CircleL2,
    Continuous (planeWaves k g) ∧ rawForced k 1 (planeWaves k g) 0

theorem incoming_eq (k : ℝ) (g : CircleL2) : synthesisValue (incoming k) g = planeWaves k g := by
  have he (x : Plane) (θ : ℝ) : projection θ x = inner ℝ x (angleDirection θ) := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp [projection,angleDirection,Real.inner_apply,mul_comm]
  unfold planeWaves incoming inc turn
  simp_rw [he]

theorem Annular.compact {S : Field} (hs : Annular S) : HasCompactSupport S := by
  apply (isCompact_closedBall (0:Plane) 5).of_isClosed_subset (isClosed_tsupport S)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hs y hy).2

variable {H : Profile} {R : Resolvent} {n : Medium} {u : Field} {U : TotalField}
variable {k B C E : ℝ} {S : Field}

theorem graf_transfer (hG : FreeGreen H) (hP : Herglotz)
    (hk : 0 < k) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hn : OriginalMedium n) (hb : ∀ x, |n x-1| ≤ B)
    (hR : cutResolvent R n k 1 (9/8)) (hr : ‖R‖ ≤ C/k)
    (hU : totalSolution n k U) (hu : Continuous u)
    (hs : Annular S) (hi : MemLp S 2 volume) (hw : rawForced k n (χ*u) S)
    (g : CircleL2) (he : ∀ x, ‖x‖ ≤ 9/8 →
      ‖freeField H k S x-synthesisValue (incoming k) g x‖ ≤ E) :
    Continuous (u-synthesisValue U g) ∧
    LocalEquation (9/8) n (k:ℂ) (u-synthesisValue U g) ∧
    diskNorm (9/8) (u-synthesisValue U g) ≤ transferCost C B*(1+k)*E := by
  obtain ⟨cv,hv,rv⟩ := hG k hk S hi hs.compact
  obtain ⟨cp,hp⟩ := hP k hk g
  obtain ⟨ct,ht,rt⟩ := hU g
  have ht' := zero_forcing hk ht
  refine ⟨hu.sub ct,local_difference hw ht' hs,?_⟩
  have hh : diskNorm (9/8) (u-synthesisValue U g) =
      diskNorm (9/8) (χ*u-synthesisValue U g) := by
    apply disk_equal
    intro x hx
    rw [Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,χ_one (by linarith),one_mul]
  rw [hh]
  rw [incoming_eq] at he
  exact volume_transfer hk hC hB hE hn hb hR hr (χ_smooth.continuous.mul hu) cv ct cp
    hw hv ht' hp (cutoff_radiates u k) rv rt he

#print axioms incoming_eq
#print axioms Annular.compact
#print axioms graf_transfer

end Helmholtz.Direct.Comparison
end
