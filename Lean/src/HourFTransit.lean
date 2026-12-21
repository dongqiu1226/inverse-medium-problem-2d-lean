import HourFDuhamel
import HourFResolution

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! LocalChartData along any sequence of admissible frequencies.
The observers need only be polynomially bounded and depend on the
restriction to the compact output rectangle. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {N k : ℕ → ℝ} {A : Op ℂ LocalOp} {F : ℝ → DiskOp}
    {lee : LeeFlow (Phase ℂ)} {B : ℂ → ℂ} {r p j a b : ℕ} {h : LensData r p}
    {rev : Bool} {δ l : ℝ} {u : ℕ → Waves area} {R : ℕ → Read}

set_option maxHeartbeats 3500000 in
theorem observe_hop (o : Optics F A lee B) (rt : RoundTheory A S)
    (d : Mesh N k) (m : Margin h δ) (hl : 1-4*δ ≤ l)
    (hab : Hop rev a b) (ha : a < 2^r) (hb : b < 2^r)
    (hu : Quasimode (medium h) (corridor h (min a b)) (scale k) u)
    (hr : Rays h A (scale k) rev l u)
    (hR : Moderate (scale k) R) (ho : ∀ n, Observes (port h b) (R n)) :
    ∃ ε : ℕ → ℝ, Negligible (scale k) ε ∧
      ∀ n, LocalChartData S (parameter (frequency r) (k n))
        (R n (u n)) (R n (aligned (spacing r) a b (u n))) (ε n) := by
  let j := min a b
  have hj := hab.valid ha hb
  obtain ⟨L,hcalc⟩ := rt.prepare (medium h) (disk_margin h).1 (frequency r) (domain h j) (globe r)
    (domain_disk h hj) (domain_round h hj)
  obtain ⟨v,w,hv,hw,hconf,hweak,he,hres⟩ :=
    cut_quasimode (disk_margin h).1 d o.interior o.green hu (corridor_open h j)
      (domain_disk h hj) (chartCut_smooth h j) (chartCut_support h j)
        (fun _ hz => chartCut_one h hz)
  obtain ⟨C,B₁,B₂,J,Z,ζ,η,hfin,hC,hJ,hcap,hs,hZ,hζ,hell,hη,hη₀,hsep⟩ :=
    hcalc.cutoffs lee (corridor h j) (port h b) (target h b rev δ) π
      (corridor_open h j) (corridor_domain h j) (port_compact h hb) (port_right h hab ha hb)
      (target_compact h hb rev δ) (fun _ hx => hx.1) Real.pi_pos
      (target_backwards lee m hab ha hb) k d.large d.anti d.zero
  obtain ⟨D,E',h₁,h₂,hD,hsmall⟩ := near_graph d L hv hw hconf hweak hres
    (frequency_pos r) hs hZ hζ hell
  have hV := mod_apply d.pos L.lift hv
  obtain ⟨hl₁,hl₂,hl₃⟩ := target_left d o.loc hl hab ha hb L hu hr hv he
  obtain ⟨hr₁,hr₂,hr₃⟩ := target_right d o.loc hl hab ha hb L hu hr hv he
  have hx := observer_errors L hcap hR ho hV hl₁ hl₂ hl₃
  have hy := observer_errors L hcap hR ho (mod_apply d.pos S.P hV) hr₁ hr₂ hr₃
  have hp (n : ℕ) := (hfin n).parity (L.lift (v n))
  simp_rw [hp] at hy
  have hT := mod_comp d.pos hR (mod_comp d.pos (mod_const _ L.read) hJ)
  have hδ := rapid_left d.pos (mod_mul d.pos (mod_norm hR) (mod_const _ ‖L.read‖)) hη
  have hδ₀ (n : ℕ) : 0 ≤ offCost R L.read η n :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hη₀ n)
  have hsep' := separated_after (S:=S) (C:=C) (B:=B₁) (J:=J) (η:=η) L.read R hsep
  refine ⟨_,rapid_cost (S:=S) d hT hC hδ hD hsmall hx hy,?_⟩
  intro n
  exact localChart S _ _ _ L.unitary (hfin n) (h₁ n) (h₂ n) (hδ₀ n) (hsep' n)

theorem adjacent (o : Optics F A lee B) (rt : RoundTheory A S)
    (d : Mesh N k) (m : Margin h δ) (hl : 1-4*δ ≤ l) (hj : j+1 < 2^r)
    (hu : Quasimode (medium h) (corridor h j) (scale k) u)
    (hr : Rays h A (scale k) rev l u) :
    ∃ ε : ℕ → ℝ, Negligible (scale k) ε ∧
      ∀ n, DirectedChart S r (k n) rev
        (panelRead h (N n) j (u n)) (panelRead h (N n) (j+1) (u n)) (ε n) := by
  have hj' : j < 2^r := (Nat.lt_succ_self _).trans hj
  cases rev with
  | false =>
    have hh : Hop false j (j+1) := rfl
    obtain ⟨ε,hε,H⟩ := observe_hop o rt d m hl hh hj' hj
      (by simpa only [min_eq_left (Nat.le_succ j)] using hu) hr
      (panel_moderate h N _ hj) (fun n => panel_observes h (N n) _)
    refine ⟨ε,hε,?_⟩
    intro n
    have h' := H n
    rw [panel_relabel h hj' hj] at h'
    exact h'
  | true =>
    have hh : Hop true (j+1) j := rfl
    obtain ⟨ε,hε,H⟩ := observe_hop o rt d m hl hh hj hj'
      (by simpa only [min_eq_right (Nat.le_succ j)] using hu) hr
      (panel_moderate h N _ hj') (fun n => panel_observes h (N n) _)
    refine ⟨ε,hε,?_⟩
    intro n
    have h' := H n
    rw [panel_relabel h hj hj'] at h'
    exact h'

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
