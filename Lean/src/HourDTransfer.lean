import HourDLAP

/-!
§4.3. Lift the small *free* error on a disk to the variable medium.
One power h is spent in this step. Both occurrences of R have the
physical normalization (-Δ−k²m)⁻¹ and both use the same sharp disk.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Radial (Profile)
open Helmholtz.Direct.Cut (Medium Resolvent)
open Helmholtz.Direct.Comparison (freeField)
open Helmholtz.WaveWindow.Control (Canonical Contrast Eligible disk_unique volume_right strength)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball volumeFactor ball_ae)
open Helmholtz.HourD (ClassicalFacts canonical_free)

variable {H : Profile} {h k S E a A C D M B b : ℝ} {u v f z : Signal} {m η : Medium}
    {G R P X : Resolvent}

theorem resolvent_error (c : ClassicalFacts H) (ha : 0 < a) (he : Eligible a m)
    (hR : Canonical R m k S) (hg : Canonical G 1 k S) (hP : Contrast m 1 P)
    (f v : Signal) :
    let d := v - outgoing k G (f+P v)
    v - outgoing k R f = d + outgoing k R (P d) := by
  intro d
  have hr (x) : outgoing k R x = outgoing k G x + outgoing k R (P (outgoing k G x)) := by
    have ht := congrArg (fun J : Op => J x) (volume_right (disk_unique c.unique) hR hg hP ha he)
    change R x = G x + R ((k:ℂ)^2 • P (G x)) at ht
    change (k:ℂ)^2 • R x = (k:ℂ)^2 • G x + (k:ℂ)^2 • R (P ((k:ℂ)^2 • G x))
    rw [ht,smul_add,map_smul P]
  have h := hr (f+P v)
  rw [map_add (outgoing k R)] at h
  unfold d
  rw [map_sub P,map_sub (outgoing k R)]
  apply sub_eq_iff_eq_add.mpr
  rw [show outgoing k R f = _ from eq_sub_of_add_eq h]
  abel

theorem residual_norm_on_disk {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᵐ x : Plane, v x = (ball S).indicator (fun y => (k:ℂ)^2*freeField H k z y) x)
    (hb : ∀ x ∈ ball S, ‖(k:ℂ)^2*freeField H k z x‖ ≤ D) :
    ‖v‖ ≤ D*volumeFactor S := by
  let u := Helmholtz.WaveWindow.FirstWave.CommonDisk.onBall S (fun _ => 1) continuous_const
  change _ ≤ D*‖u‖
  rw [← Real.norm_of_nonneg hd,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he,Lp.coeFn_smul D u,ball_ae S (fun _ => 1) continuous_const] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,norm_smul,show u x = _ from hz]
  by_cases hs : x ∈ ball S
  · rw [indicator_of_mem hs,indicator_of_mem hs,norm_one,mul_one,Real.norm_of_nonneg hd]
    exact hb x hs
  simp [hs]

def transferCost (A M b C S : ℝ) := (1+A*b*M)*C*volumeFactor S

theorem transfer_cost_nn (hA : 0 ≤ A) (hm : 0 ≤ M) (hb : 0 ≤ b) (hc : 0 ≤ C) (S : ℝ) :
    0 ≤ transferCost A M b C S := by
  have hS : 0 ≤ volumeFactor S := norm_nonneg _
  unfold transferCost
  positivity

theorem residual_gain (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hb : h*k ≤ b)
    (hA : 0 ≤ A) (hR : ‖R‖ ≤ A/k) (hP : ‖P‖ ≤ M)
    (hc : 0 ≤ C) (hv : ‖v‖ ≤ C*h*‖f‖*volumeFactor S) :
    ‖v + outgoing k R (P v)‖ ≤ transferCost A M b C S * ‖f‖ := by
  have hM := (norm_nonneg _).trans hP
  have hS : 0 ≤ volumeFactor S := norm_nonneg _
  have hj := ((outgoing k R).le_opNorm (P v)).trans (mul_le_mul (outgoing_norm hk hR hA)
    ((P.le_opNorm v).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
    (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add le_rfl hj).trans ?_)
  calc
    _ = (1+A*k*M)*‖v‖ := by ring
    _ ≤ (1+A*k*M)*(C*h*‖f‖*volumeFactor S) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (h+A*(h*k)*M)*(C*volumeFactor S*‖f‖) := by ring
    _ ≤ (1+A*b*M)*(C*volumeFactor S*‖f‖) := mul_le_mul_of_nonneg_right
      (add_le_add hu (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA) hM))
        (by positivity)
    _ = _ := by unfold transferCost; ring

def freeSmall (H : Profile) (S k h C : ℝ) (f z : Signal) : Prop :=
  weightedTail z ∧ ∀ x ∈ ball S, ‖(k:ℂ)^2*freeField H k z x‖ ≤ C*h*‖f‖

theorem lap_gain (c : ClassicalFacts H) (lap : FreeLAP H) (ha : 0 < a)
    (he : Eligible a m) (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hb : h*k ≤ b)
    (hE : (h*k)^2 = E) (hS : 3/2 < S) (hp : Contrast m 1 P) (hP : ‖P‖ ≤ M)
    (hr : Canonical R m k S) (hA : 0 ≤ A) (hR : ‖R‖ ≤ A/k)
    (hc : 0 ≤ C) (hf : ∀ᵐ y : Plane, y ∉ ball S → f y = 0)
    (hst : stationary m h (E:ℂ) u (f+z)) (hz : freeSmall H S k h C f z) :
    ‖(E:ℂ) • restrictDisk S u - outgoing k R f‖ ≤ transferCost A M b C S * ‖f‖ := by
  obtain ⟨G,hg⟩ := canonical_free c.nicholson c.relations c.green hk hS
  have hcut := lap_cut c lap hh hk hE hS he hp hg hf hst hz.1
  have ht := residual_norm_on_disk (show 0 ≤ C*h*‖f‖ by positivity) hcut hz.2
  rw [resolvent_error c ha he hr hg hp]
  exact residual_gain hh hu hk hb hA hR hP hc ht

theorem localize_gain {J : ℝ} (hXS : J < S) (hη : plateau η 2 J)
    (hx : spatial η X) (hX : ‖X‖ ≤ 1)
    (hE : E ∈ Icc (a^2) (b^2)) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hv : ‖v‖ ≤ B*‖X f‖)
    (hc : ‖(E:ℂ) • restrictDisk S (u+v) - outgoing k R (X f)‖ ≤ D * ‖X f‖) :
    ‖X (outgoing k R (X f) - (E:ℂ) • u)‖ ≤ (D+b^2*B)*‖f‖ := by
  have hcontract (w : Signal) := (X.le_opNorm w).trans
    (mul_le_of_le_one_left (norm_nonneg _) hX)
  have hid : X (restrictDisk S (u+v)) = X (u+v) := by
    apply Lp.ext
    filter_upwards [hx (restrictDisk S (u+v)),hx (u+v),restrictDisk_ae S (u+v)]
      with x h₁ h₂ h₃
    by_cases hh : x ∈ ball S
    · rw [h₁,h₂,h₃,indicator_of_mem hh]
    have hj := hXS.le.trans (le_of_not_gt (mt mem_ball.mpr hh))
    rw [h₁,h₂,hη.2.2.2.2 _ hj]
    simp
  have heq : X (outgoing k R (X f) - (E:ℂ) • u) =
      (E:ℂ) • X v - X ((E:ℂ) • restrictDisk S (u+v) - outgoing k R (X f)) := by
    rw [map_sub,map_sub,map_smul,map_smul,hid,map_add,smul_add]
    abel
  have he := (sq_nonneg _).trans hE.1
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg he]
  have ht := (hcontract _).trans hc
  have hm := mul_le_mul hE.2 ((hcontract _).trans hv) (norm_nonneg _) (sq_nonneg _)
  exact (add_le_add hm ht).trans ((show b^2*(B*‖X f‖)+D*‖X f‖ =
    (D+b^2*B)*‖X f‖ by ring).trans_le
      (mul_le_mul_of_nonneg_left (hcontract _) (by positivity)))

#print axioms resolvent_error
#print axioms lap_gain
#print axioms localize_gain
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
