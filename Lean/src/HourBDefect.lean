import HourBDivergence
import HourBTail
import HourBCuts
import HourEBoundary

/-! main.tex 1526–1540. The same physical correction on a disk gives
the boundary and interior expansions. The defect consists of an L²
source in the core and an outer commutator represented by separated
free kernels. The exact point source has the same normalization. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Radial (Profile)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.SmoothRows Helmholtz.Paper.WKB
open Helmholtz.Direct.Cut (Space Resolvent)
open Helmholtz.Direct.Comparison (freeField)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Optimality.AngularParity.Disk.Wide (CutAt pointSourcesE)
open Helmholtz.Simple.PhaseLift.Single (wkb)
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1900000

variable {s : Survey} {o : Observation} {k L C M : ℝ} {n : Medium}
  {H : Profile} {R : Resolvent} {S : Set Medium}

theorem cut_values {u v F : Wave} {g q f : Space} (hL : L ≤ 7)
    (hu : agreesOn u g L)
    (hv : agreesOn (v-u) (R (f+(k:ℂ)^2 • q)) 7) :
    agreesOn v (correctedWave R k g q f) L := by
  have he : correctedWave R k g q f = g + R (f+(k:ℂ)^2 • q) := by
    rw [correctedWave,map_add,map_smul]
    abel
  rw [he]
  filter_upwards [hu,hv,Lp.coeFn_add g (R (f+(k:ℂ)^2 • q))] with x hx hy hz hw
  rw [hz,Pi.add_apply,hx hw,hy (hw.trans hL),Pi.sub_apply]
  abel

structure Settings (s : Survey) where
  L : ℝ
  l : ℝ
  Q : ℝ
  P : ℝ
  B : ℝ
  D : ℝ
  d : Outer
  hl : 0 < l
  hll : l < L
  hL : 1 ≤ L
  h₇ : L ≤ 7
  hQ : 0 ≤ Q
  hP : 0 ≤ P
  hB : 0 ≤ B
  hD : 0 ≤ D
  interior : diskInterior L l Q
  trace : diskInequalities l s.b P

def Settings.price (d : Settings s) (C M : ℝ) :=
  let A := radiusMass d.L*d.d.price
  let B := radiusMass 7*d.B
  let G := A+C*M*A+C*B
  d.Q*(G+B+G*(M+1))

theorem Settings.nonneg (d : Settings s) (hc : 0 ≤ C) (hm : 0 ≤ M) : 0 ≤ d.price C M := by
  have h₁ := radiusMass_nn d.L
  have h₂ := radiusMass_nn 7
  have h₃ := d.d.nonneg
  have h₄ := d.hB
  have h₅ := d.hQ
  unfold price
  dsimp
  positivity

def Settings.volume (d : Settings s) (hc : 0 ≤ C) (hm : 0 ≤ M) : VolumeSettings s :=
  ⟨d.l,d.P,d.price C M,d.D,d.hP,d.nonneg hc hm,d.hD,d.trace⟩

/-- The field w is the patched approximate solution before applying the
outgoing inverse. F is the transport and gluing defect, U the outer
commutator. The latter vanishes in the larger receiver disk. -/
def At (d : Settings s) (H : Profile) (o : Observation) (n : Medium)
    (k t : ℝ) (w : Wave) : Prop :=
  Continuous (w-pointField s o n k t) ∧ (∀ x, 7 < ‖x‖ → w x = 0) ∧
  ∃ F U : Wave, approximate k n w F U (pointMass s k t) ∧
    Measurable F ∧ (∀ x, 7 < ‖x‖ → F x = 0) ∧
    (∀ x, ‖F x‖ ≤ d.B/Real.sqrt k) ∧
    MemLp U 2 volume ∧ HasCompactSupport U ∧ (∀ x, ‖x‖ < d.L → U x = 0) ∧
    ∀ x, ‖x‖ ≤ d.L → d.d.phase k (freeField H k U x)

theorem correction (c : ClassicalFacts H) (hk : 1 ≤ k) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hcut : CutAt H n k C R) (hn : ∀ x, |n.n x-1| ≤ M)
    (hs : pointSourcesE H s o S k) (hn' : n ∈ S)
    {d : Settings s} {patch : ℝ → Wave} (hp : ∀ t, At d H o n k t (patch t)) :
    BoundarySettingsE.Correction (d.volume hc hm) o n k patch := by
  intro t
  have hk' := zero_lt_one.trans_le hk
  obtain ⟨hv,hw,F,U,he,hF,hF',hb,hU,hU',hz,ht⟩ := hp t
  obtain ⟨_,hw'⟩ := hs.sources
  obtain ⟨hu,hur,_⟩ := hw' n hn' t
  let v := patch t-pointField s o n k t
  have he' : rawForced k n.n v (F+U) := remove_point hk' he hu
  have hr : radiates (1/k) v := (radiating_cutoff hw k).sub hur
  let u := freeField H k U
  obtain ⟨hu₁,hu₂,hu₃⟩ := c.green k hk' U hU hU'
  obtain ⟨g,hg,hg'⟩ := Outer.vector hk' cartesian_divergence hu₁ ht
  obtain ⟨f,hf,hf'⟩ := core_vector hk' d.hB hF hb hF'
  obtain ⟨q,hq,hq'⟩ := cutoff_multiplier n.cont hn g
  have hrep : agreesOn (v-u) (R (f+(k:ℂ)^2 • q)) 7 :=
    hcut.cut (v-u) (shiftedLoad n k u F) _ (hv.sub hu₁) (shift_support n k u hF')
      (shifted_values d.hL hg hq hf k) (shift_free he' hu₂) (hr.sub hu₃)
  have hc' := cut_values (F := F) d.h₇ hg hrep
  have hfL : agreesOn F f d.L := hf.mono fun _ h _ ↦ h
  have hn₁ (x : Plane) : |n.n x| ≤ M+1 := by
    simpa only [sub_add_cancel,abs_one] using
      (abs_add_le (n.n x-1) 1).trans (add_le_add (hn x) le_rfl)
  exact ⟨hv,interior_remainder hk hc hm (mul_nonneg (radiusMass_nn _) d.d.nonneg)
    (mul_nonneg (radiusMass_nn _) d.hB) hcut.norm hg' hq' hf' d.hl d.hll d.hQ
    d.interior hc' hfL n.cont hv (local_of_raw hk' he' hz) hn₁⟩

def InteriorValues (d : Settings s) (o : Observation) (n : Medium) (k : ℝ)
    (patch : ℝ → Wave) : Prop :=
  Measurable (Function.uncurry (bulk s o n k)) ∧
  ∃ a : InteriorPhase,
    (∀ x ∈ ball (0:Plane) 1, ∀ t, |a x t-(s.model n).correction x t| ≤
      d.D*(Real.sqrt k)⁻¹) ∧
    (∀ x ∈ ball (0:Plane) 1, ∀ t, patch t x =
      wkb k ((s.model n).travel x t) ((s.model n).base x t) (a x t))

theorem interior_values {d : Settings s} {patch : ℝ → Wave} (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hp : InteriorValues d o n k patch)
    (he : BoundarySettingsE.Correction (d.volume hc hm) o n k patch) :
    (d.volume hc hm).At o n k := by
  obtain ⟨h,a,ha,hb⟩ := hp
  refine ⟨h,a,fun t ↦ patch t - pointField s o n k t,he,ha,?_⟩
  intro x hx t
  dsimp only
  rw [Pi.sub_apply,hb x hx t,sub_sub_cancel,bulk,if_pos hx] <;> rfl

#print axioms correction
#print axioms interior_values
end Helmholtz.Simple.Upper.Defect
end
