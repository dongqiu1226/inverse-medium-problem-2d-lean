import CnVolumeFactor

/-!
Lemma 3.2, lines 637–658. Use precisely the cut resolvent from Lemma 2.2,
with loads supported in the closed unit disk and output through radius 9/8.
The factor k² in the physical contrast load and k⁻¹ in the resolvent bound
combine to one power of k, uniformly in the transfer from the free error.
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


variable {n : Medium} {k B E C : ℝ} {w v t p S : Field} {R : Resolvent}

theorem local_response (hk : 0 < k) (hC : 0 ≤ C) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hn : OriginalMedium n) (hb : ∀ x, |n x-1| ≤ B)
    (hR : cutResolvent R n k 1 (9/8)) (hr : ‖R‖ ≤ C/k)
    (hv : Continuous v) (he : ∀ x, ‖x‖ ≤ 9/8 → ‖v x‖ ≤ E)
    (hw : Continuous w) (hd : rawForced k n w (defect n k v))
    (hs : radiates (1/k) w) :
    diskNorm (9/8) w ≤ C*B*volumeFactor 2*k*E := by
  have h₁ := defect_continuous hn.1.continuous k hv
  have h₂ := defect_zero hn.2.2 k v
  let f := onBall 2 (defect n k v) h₁
  have hf : ‖f‖ ≤ k^2*B*E*volumeFactor 2 :=
    ball_norm h₁ (by positivity) (fun x _ ↦ defect_size k hb hn.2.2 hB hE he x)
  have ha := hR w (defect n k v) f hw (disk_support h₂) (disk_load h₁ h₂) hd hs
  apply (disk_output hw (R f) ha).trans
  apply (R.le_opNorm f).trans
  apply (mul_le_mul hr hf (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp <;> ring)

def transferCost (C B : ℝ) := volumeFactor (9/8) + C*B*volumeFactor 2

theorem transfer_nn (hC : 0 ≤ C) (hB : 0 ≤ B) : 0 ≤ transferCost C B :=
  add_nonneg (factor_nonneg _) (mul_nonneg (mul_nonneg hC hB) (factor_nonneg _))

theorem volume_transfer (hk : 0 < k) (hC : 0 ≤ C) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hn : OriginalMedium n) (hb : ∀ x, |n x-1| ≤ B)
    (hR : cutResolvent R n k 1 (9/8)) (hr : ‖R‖ ≤ C/k)
    (cw : Continuous w) (cv : Continuous v) (ct : Continuous t) (cp : Continuous p)
    (hw : rawForced k n w S) (hv : rawForced k 1 v S)
    (ht : rawForced k n t 0) (hp : rawForced k 1 p 0)
    (rw' : radiates (1/k) w) (rv : radiates (1/k) v) (rt : radiates (1/k) (t-p))
    (he : ∀ x, ‖x‖ ≤ 9/8 → ‖(v-p) x‖ ≤ E) :
    diskNorm (9/8) (w-t) ≤ transferCost C B*(1+k)*E := by
  have hd := distribution_factor hw hv ht hp
  have cd : Continuous (adjust w v t p) := (cw.sub cv).sub (ct.sub cp)
  have h₁ := local_response hk hC hB hE hn hb hR hr (cv.sub cp) he cd hd
    ((rw'.sub rv).sub rt)
  have h₂ := disk_sup (r := 9/8) (cv.sub cp) hE (fun x hx ↦ he x hx.le)
  have hh : w-t = adjust w v t p + (v-p) := by unfold adjust; abel
  rw [hh]
  apply (disk_add _ cd (cv.sub cp)).trans
  rw [transferCost]
  linarith only [h₁,h₂,show 0 ≤ volumeFactor (9/8)*k*E from
    mul_nonneg (mul_nonneg (factor_nonneg _) hk.le) hE,
    show 0 ≤ C*B*volumeFactor 2*E from mul_nonneg
      (mul_nonneg (mul_nonneg hC hB) (factor_nonneg _)) hE]

#print axioms local_response
#print axioms transfer_nn
#print axioms volume_transfer

end Helmholtz.Direct.Comparison
end
