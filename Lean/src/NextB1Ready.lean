import NextB1Directions
import NextB3Draw
import HourBGeometry

/-! Choice of one physical survey. The exterior radius and the Jacobi
floor precede the choice of the angular patch. The patch does not
affect any measured phase, ray, density or WKB correction. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Paper.Stationary (Distinct)
open Helmholtz.Paper.Stationary.Polar (arclength)
open Helmholtz.Paper.Stationary.Critical (angleFloor angleFloor_pos)
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.Simple.Upper.Defect.Cone (emitted emitted_periodic)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology Real ContDiff
set_option maxHeartbeats 3800000

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey}
  {γ R r C H W m : ℝ}

def instrument (γ c A : ℝ) (hg : 0 < γ) (hc : 0 < c) :=
  survey γ c A 1 hg hc one_pos (emitted (1+γ) γ)

theorem Collar.polar (d : Collar hs γ) (hJ : JacobiSignFormula)
    (hj : @Jets.PolarJets (Param S) (TopologicalSpace.metrizableSpaceMetric _) (media hs)
      (1+3*γ)) : RegularPolar hs (1+3*γ) := by
  have hp := d.pos
  exact polar_regular hJ hs (by linarith) (fun a =>
    smaller (d.simple a) (by linarith) (by linarith)) hj

private theorem upper_localJ {n : Medium} {x y : Plane} {b B d : ℝ}
    (hc : Jets.Comparable n R d B) (hB : 0 ≤ B) (hb : b < R)
    (hx : ‖x‖ < b) (hy : ‖y‖ = b) : localJ R n y x ≤ B*(2*R) := by
  have he : y ≠ x := fun h => hx.ne ((congrArg norm h.symm).trans hy)
  rw [localJ_eq (hy.trans_lt hb) (hx.trans hb) he]
  exact (hc y x (hy.trans_lt hb).le (hx.trans hb).le he).2.trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le y x).trans (by linarith)) hB)

set_option maxHeartbeats 480000 in
theorem RegularPolar.choose (h : RegularPolar hs (1+3*γ)) (hg : 0 < γ)
    (H : NormalVariationFormula) (hne : S.Nonempty) :
    ∃ c C : ℝ, ∃ hc : 0 < c, 0 < C ∧
      ∀ A : ℝ, ∀ a, let v := instrument γ c A hg hc;
          Adaptive.Geodesics v (media hs a) (aim v.b (media hs a)) (1+3*γ/4) ∧
          ∀ x ∈ ball (0:Plane) v.D, ∀ t,
            (v.model (media hs a)).fromBoundary x t ≤ C := by
  letI : MetricSpace (Param S) := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  obtain ⟨d,B,hd,hB,hc⟩ := h.jets.compare h.simple (fun a => (media_spec hs a).2.2.1) h.unfocal
  let r := 1+3*γ/4
  let c := min d (angleFloor (1+γ) r)
  have hp : 0 < c := lt_min hd (angleFloor_pos (by unfold r; linarith) (by unfold r; linarith))
  refine ⟨c,B*(2*(1+3*γ)),hp,by positivity,?_⟩
  intro A a
  let v := instrument γ c A hg hp
  have ha : Physical v (1+3*γ) :=
    survey_physical γ c A 1 hg hp one_pos (emitted (1+γ) γ)
  have hR : v.D < r := by change 1+γ/2 < 1+3*γ/4; linarith
  have hb : r < v.b := by change 1+3*γ/4 < 1+γ; linarith
  refine ⟨ha.geodesics H (media_spec hs a).2.2.1 (smooth_disk hs hne a (h.simple a))
    (h.unfocal a) hR hb (min_le_right _ _) (hc a) (min_le_left _ _),?_⟩
  intro x hx t
  have hx' := (mem_ball_zero_iff.mp hx).trans v.hb
  exact upper_localJ (y := boundaryPoint v.b t) (hc a) hB.le ha.radius hx'
    (boundary_radius (b:=v.b) (zero_lt_one.trans (v.hd.trans v.hb)) t)

theorem Physical.times (h : Physical s R) (hd : ∀ a, SimpleDisc (media hs a) R)
    (hne : S.Nonempty) (o : Observation) (hm : m = order o.degree o.β)
    (h₁ : ∀ n ∈ S, PhaseLift.Regular (regularTime s n) o.M)
    (h₂ : ∀ n ∈ S, HolderTop (regularTime s n) (o.degree+1) o.β o.H) :
    GeometricTimes s o S m := by
  refine ⟨hm,?_⟩
  intro n hn
  refine ⟨h₁ n hn,h₂ n hn,?_⟩
  obtain ⟨a,rfl⟩ := covers hs hn
  exact ⟨_,(smooth_disk hs hne a (hd a)).exit (s.hd.trans s.hb) h.radius⟩

theorem Physical.patched (h : Physical s R) (δ : ℝ) (hδ : 0 < δ) :
    Physical (s.withPatch δ hδ) R :=
  ⟨⟨h.radius,h.jacobi,h.entry,h.center⟩,h.cosine,h.ends⟩

theorem Physical.finish (h : Physical s R) (p : RegularPolar hs R) (hne : S.Nonempty)
    (hp : PolarJacobiFormula) (hL : SantaloIdentity)
    (hf : ∀ a, BoundaryLaunchFamily s.b (media hs a))
    (hF : FiniteMorse.RealArc.FresnelLimit)
    (ha : Adaptive.Family s hs r H m W)
    (hjet : ∀ n ∈ S, (s.model n).Regular s.D s.A)
    (hcor : s.correct = emitted s.b γ) :
    ∃ δ, ∃ hδ : 0 < δ, let v := s.withPatch δ hδ;
        v.Valid S ∧ Nonempty (CylinderAtlas v hs) ∧ StationaryAtlas v S ∧
        (∃ c B, 0 < c ∧ ∀ n ∈ S, ∃ g : Coeffs, g.OnDisk R c B ∧ FullIdentityE v n g) ∧
        (∀ n ∈ S, DiskChangeE v n) := by
  have hd := fun a => smooth_disk hs hne a (p.simple a)
  have hb := s.hd.trans s.hb
  have hq := p.fan hp hL hne h.toAligned
  obtain ⟨⟨cyl⟩,_⟩ := p.atlas hne h.radius h.jacobi hq hf
  have hmeas : ∀ n ∈ S, ∀ e, Measurable (fun q => s.endpoint n q e) := by
    intro n hn e
    obtain ⟨a,rfl⟩ := covers hs hn
    rw [h.ends]
    exact (hd a).endpoint_meas hb h.radius ((hd a).entry_measurable hb h.radius
      (continuous_interior_map hs hne a false)).1 e
  obtain ⟨δ,hδ,hstat⟩ := ha.stationary cyl hF hjet hmeas
    (fun n _ x _ => ⟨by rw [hcor]; exact emitted_periodic s γ n x,h.periodic_cosine n x⟩)
    (fun n hn => h.orientation (by
      obtain ⟨a,rfl⟩ := covers hs hn
      exact smaller (p.simple a) hb.le h.radius.le))
  have h' := h.patched δ hδ
  obtain ⟨⟨cyl'⟩,hu,hw⟩ := p.atlas hne h'.radius h'.jacobi
    (p.fan hp hL hne h'.toAligned) hf
  exact ⟨δ,hδ,hstat.valid cyl',⟨cyl'⟩,hstat,hu,hw⟩

#print axioms RegularPolar.choose
#print axioms Physical.times
#print axioms Physical.finish
end Helmholtz.Simple.Upper.Incoming.Boundary
end
