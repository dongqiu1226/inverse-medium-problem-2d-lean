import WFA2Canonical
import WFA2Measured
import CnIncidentEquation
import CnMeasuredIdentity
import CnFreeCut

/-!
Realize the same measured pair in the plane-wave radiation problem.
No choice of representatives is required to be continuous. The observation
angle is reversed only for the pointwise identity before taking the L²
pairing, so no continuity of the piecewise reversal map is used.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.Radial
open Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.Paper.SmoothRows (cutResolvent)
namespace Helmholtz.WFA2

variable {n : Medium} {k α S : ℝ} {P R : Resolvent} {u : Field} {H : Profile}

theorem probe_load (hn : OriginalMedium n) (hp : Contrast n 1 P) (k α : ℝ) :
    ∀ᵐ x : Plane, strength k P (probe k α) x = defect n k (inc k α) x := by
  filter_upwards [contrast_action hp k (probe k α), probe_ae k α] with x hx hy
  rw [hx, hy]
  by_cases he : x ∈ ball 1
  · simp [he, defect]
  have hz : 1 ≤ ‖x‖ := le_of_not_gt (fun h ↦ he (mem_ball.mpr h))
  simp [hn.edge hz, defect]

theorem total_in_disk (hn : OriginalMedium n) (hp : Contrast n 1 P)
    (hc : cutResolvent R n k 1 1) (hl : Lippmann H) (hG : FreeGreen H)
    (hk : 0 < k) (hu : OutgoingSolution n k α u) :
    ∀ᵐ x : Plane, ‖x‖ < 1 →
      (probe k α + R (strength k P (probe k α))) x = u x := by
  obtain ⟨hw, ho⟩ := incident_load hl hG hn hk hu
  have hs := disk_support (f := defect n k (inc k α))
    (fun x hx ↦ defect_unit hn k _ x hx.le)
  have hh := hc _ _ _ (hu.1.1.continuous.sub (incident_smooth k α).continuous)
    hs (probe_load hn hp k α) hw ho
  filter_upwards [hh, probe_ae k α, Lp.coeFn_add (probe k α)
    (R (strength k P (probe k α)))] with x hx hy hz
  intro h
  rw [hz, Pi.add_apply, hx h.le, hy, indicator_of_mem (mem_ball.mpr h), Pi.sub_apply]
  abel

theorem moment_pairing (hp : Contrast n 1 P) {v : Space}
    (hv : ∀ᵐ x : Plane, ‖x‖ < 1 → v x = u x) (k θ : ℝ) :
    moment n k u θ = inner ℂ (probe k (opposite θ)) (P v) := by
  rw [moment, unitDisk, ← integral_indicator ball_meas, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv, hp v, probe_ae k (opposite θ)] with x hx hy hz
  rw [hz]
  by_cases he : x ∈ ball 1
  · have he' : x ∈ ballOne := he
    rw [indicator_of_mem he', indicator_of_mem he, hy, hx (mem_ball.mp he)]
    simp [densitySource, RCLike.inner_apply', opposite_conj, mul_comm]
  · have he' : x ∉ ballOne := he
    rw [indicator_of_notMem he', indicator_of_notMem he, inner_zero_left]

theorem measured_pattern (h : Nicholson H) (d : Relations H)
    (hl : Lippmann H) (hG : FreeGreen H) (hs : OutgoingHankel H)
    (hn : OriginalMedium n) (hp : Contrast n 1 P) {V : ℝ → Resolvent}
    (hc : cutResolvent (V k) n k 1 1) (hk : 0 < k)
    (hu : OutgoingSolution n k α u) {A : ℝ → ℂ} (ha : Pattern k (u-inc k α) A)
    (β : ℝ) : A β = measured P V probe k β α := by
  obtain ⟨θ, rfl⟩ := reverse_parameter β
  rw [far_moment h d hl hs hk hn hu ha,
    moment_pairing hp (total_in_disk hn hp hc hl hG hk hu)]
  rfl

#print axioms probe_load
#print axioms total_in_disk
#print axioms moment_pairing
#print axioms measured_pattern
end Helmholtz.WFA2
end

noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic Helmholtz.Direct.Comparison
open Helmholtz.Radial Helmholtz.WaveWindow.Control
namespace Helmholtz.WFA2

theorem canonical_family {A : Set Medium} {S : ℝ} (hp : PointwiseSolvable S A) :
    ∃ R : Medium → ℝ → Resolvent, ∀ n ∈ A, ∀ k : ℝ, 0 < k → Canonical (R n k) n k S := by
  have hh (n : Medium) (k : ℝ) : ∃ R : Resolvent, n ∈ A → 0 < k → Canonical R n k S := by
    by_cases h : n ∈ A ∧ 0 < k
    · obtain ⟨R, hr⟩ := hp n h.1 k h.2
      exact ⟨R, fun _ _ ↦ hr⟩
    exact ⟨0, fun hn hk ↦ (h ⟨hn, hk⟩).elim⟩
  choose R hr using hh
  exact ⟨R, fun n hn k hk ↦ hr n k hn hk⟩

theorem axis_of_family {H : Profile} {S : ℝ} {G : ℝ → Resolvent}
    (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hG : FreeGreen H) (hs : OutgoingHankel H) (hd : DiskUnique)
    (hS : 3/2 < S) (hg : FreeCut S G)
    {R : Medium → ℝ → Resolvent}
    (hr : ∀ n : Medium, OriginalMedium n → ∀ k : ℝ, 0 < k → Canonical (R n k) n k S) :
    AxisContinuity := by
  intro n hn W hw
  obtain ⟨a, ha, he⟩ := eligible_of_original hn
  obtain ⟨P, hP⟩ := contrast_exists hn.1.continuous hn.2.2 zero_le_one
  have hc (k : ℝ) (hk : 0 < k) : ContinuousAt (R n) k :=
    canonical_continuous hd ha he hg hP (hr n hn) hk
  apply (measured_continuous P hc probe_continuous).congr
  intro q hq
  have hk : 0 < q.1 := hq.1
  obtain ⟨u, hu, hA⟩ := hw _ hk q.2.2
  have h₁ : 1 < S := by linarith
  have hcut := cut_from_canonical hd (hr n hn _ hk) ha he hk hS h₁ h₁
  exact measured_pattern h d hl hG hs hn hP (V := R n) hcut hk hu hA q.2.1

theorem axis_of_free {H : Profile} {S : ℝ} {G : ℝ → Resolvent}
    (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hG : FreeGreen H) (hs : OutgoingHankel H) (hd : DiskUnique)
    (hS : 3/2 < S) (hg : FreeCut S G)
    (hp : PointwiseSolvable S {n | OriginalMedium n}) :
    AxisContinuity := by
  obtain ⟨R, hr⟩ := canonical_family hp
  exact axis_of_family h d hl hG hs hd hS hg hr

theorem axis_continuity {H : Profile} {S : ℝ}
    (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hG : FreeGreen H) (hs : OutgoingHankel H) (hd : HomogeneousUnique)
    (hS : 3/2 < S) (hp : PointwiseSolvable S {n | OriginalMedium n}) :
    AxisContinuity := by
  have h₀ : OriginalMedium 1 := ⟨contDiff_const, fun _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩
  have hfree : PointwiseSolvable S {1} := by
    rintro m hm
    rw [Set.mem_singleton_iff] at hm
    subst m
    exact hp 1 h₀
  obtain ⟨G, hg⟩ := free_cut h d hG (disk_unique hd) hS hfree
  exact axis_of_free h d hl hG hs (disk_unique hd) hS hg hp

#print axioms canonical_family
#print axioms axis_of_family
#print axioms axis_of_free
#print axioms axis_continuity
end Helmholtz.WFA2
end
