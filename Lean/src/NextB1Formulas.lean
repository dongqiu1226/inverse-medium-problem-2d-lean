import NextB1EntryMeas

/-! Single-metric classical formulas listed in the README, §5.2–5.7.
These are transparent propositions, not declarations of the formulas.
All launches, Jacobi data, time windows and their measurability have to
be verified afresh at an application. No family, survey, stability
constant, or estimate is among the conclusions. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution)
open Helmholtz.WFB1.Jacobi (Path FieldAt)
open Helmholtz.WFB1.Rays (gauss)
open scoped Topology Real ContDiff ENNReal unitInterval
set_option maxHeartbeats 2600000

/-- Scalar normal Jacobi IVP on a simple disk, in affine time on [0,1].
The length parameter in FieldAt converts affine time to optical time. -/
def JacobiSignFormula : Prop :=
  ∀ (n : Medium) (b : ℝ), 1 < b → SimpleDisc n b → ContDiff ℝ 4 n.n →
    ∀ (x v : Plane) (Z : Orbit), solution n x v Z →
    (∀ t ∈ Icc (0:ℝ) 1, ‖(Z t).1‖ ≤ b) →
    ∀ (K : Path) (J : ℝ), (∀ t : I, K t = gauss n (Z t).1) →
    FieldAt (initialSpeed n x v) K J → 0 < J

/-- Polar volume in conformal coordinates, with Lebesgue area rather
than optical area on the right. Both angular origins differing by π
give the same formula. The right endpoint of each ray is included. -/
def PolarJacobiFormula : Prop :=
  ∀ (n : Medium) (b : ℝ), 1 < b → SimpleDisc n b → ContDiff ℝ 4 n.n →
    ∀ (x : Plane), ‖x‖ < b → ∀ (e : Bool) (Z : ℝ → Orbit) (d : ℝ → ℝ)
      (j : Plane → ℝ),
    (∀ θ, solution n x (orientedV n x e θ) (Z θ)) →
    (∀ θ, 0 < d θ ∧ ‖(Z θ (d θ)).1‖ = b ∧
      ∀ u ∈ Ioo 0 (d θ), ‖(Z θ u).1‖ < b) →
    Measurable d → Measurable (fun p : Fan => (Z p.1 p.2).1) → Measurable j →
    (∀ θ, ∀ t ∈ Ioc 0 (d θ), ∃ K : Path,
      (∀ s : I, K s = gauss n (Z θ (t*s)).1) ∧ FieldAt t K (j (Z θ t).1)) →
    Measure.map (fun p : Fan => (Z p.1 p.2).1)
      ((rayVolume.restrict (raysTo d)).withDensity (fun p =>
        ENNReal.ofReal (j (Z p.1 p.2).1 / n.n (Z p.1 p.2).1))) = diskArea b

/-- Single-metric Santaló for coordinates (arclength, tangential
momentum, time). The equation specifying Q uses the complete phase
state, not only its spatial projection. -/
def SantaloIdentity : Prop :=
  ∀ (n : Medium) (b : ℝ), 1 < b → SimpleDisc n b → ContDiff ℝ 4 n.n →
    ∀ (u : Rays) (τ : ExitTimes) (Q : Entry) (P : Center),
    (∀ q ∈ incomingWindow b, incomingPath n b q (u n q,τ n q)) →
    (∀ x : Plane, ‖x‖ < b → ∀ θ : ℝ, Q x θ ∈ incomingWindow b ∧
      P x θ ∈ Ioo 0 (τ n (Q x θ)) ∧ u n (Q x θ) (P x θ) = (x,opticalV n x θ)) →
    MeasurableSet (flightDomain n τ) → Measurable (flightMap n u) →
    Measurable (Function.uncurry Q) → Measurable (Function.uncurry P) →
    Measure.map (flightMap n u)
      (((incomingMeasure b).prod volume).restrict (flightDomain n τ)) =
      Measure.map (phaseMap Q) (opticalVolume n b)

variable {n : Medium} {b R t : ℝ} {x y v : Plane}

theorem unfocal_of_sign (h : JacobiSignFormula) (hb : 1 < b) (hd : SimpleDisc n b)
    (hn : ContDiff ℝ 4 n.n) : Jets.Unfocal n b := by
  intro x y hx hy he
  have hv : ValidPair n b x y := ⟨hd,hx,hy⟩
  exact h n b hb hd hn x _ _ hv.sol (fun _ ht => hv.inside ht)
    _ _ (hv.curvature_eq hn) (hv.scaled he)

theorem InteriorShot.nonconstant (h : InteriorShot b n x v) (ht : 0 < t)
    (hy : ‖(traceRay n x v t).1‖ ≤ b) : x ≠ (traceRay n x v t).1 := by
  intro he
  have hp : ValidPair n b x x := ⟨h.simple,h.inner.le,h.inner.le⟩
  have heq := hp.eq (scale_orbit h.sol t) (by simpa [rescaleOrbit] using he.symm)
  have hz : velocity n x x = 0 := by
    have ha := same_point hp
    rw [distance,initialSpeed] at ha
    exact norm_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left
      (Real.sqrt_pos.mpr (n.pos x)).ne')
  rw [velocity,heq,rescaleOrbit,mul_zero,h.sol.1] at hz
  exact h.nonzero ((smul_eq_zero.mp hz).resolve_left ht.ne')

theorem InteriorShot.segment_le (h : InteriorShot b n x v)
    (ht : t ∈ Ioc 0 (exitAt b n x v)) : ‖(traceRay n x v t).1‖ ≤ b := by
  rcases ht.2.eq_or_lt with he|he
  · exact he.symm ▸ h.hit.2.le
  exact (h.before ht.1 he).le

theorem InteriorShot.fieldAt (h : InteriorShot b n x v) (hn : ContDiff ℝ 4 n.n)
    (hv : initialSpeed n x v = 1) (hR : b < R) (ht : t ∈ Ioc 0 (exitAt b n x v)) :
    ∃ K : Path, (∀ s : I, K s = gauss n (traceRay n x v (t*s)).1) ∧
      FieldAt t K (localJ R n x (traceRay n x v t).1) := by
  let y := (traceRay n x v t).1
  have hy := h.segment_le ht
  have he := h.nonconstant ht.1 hy
  have hp : ValidPair n b x y := ⟨h.simple,h.inner.le,hy⟩
  have hz := hp.eq (scale_orbit h.sol t) (by simp [rescaleOrbit,y])
  have hd : distance n x y = t := by
    rw [distance,velocity,hz,rescaleOrbit,mul_zero,h.sol.1,initialSpeed,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht.1]
    change Real.sqrt (n.n x) * (t * ‖v‖) = _
    rw [mul_left_comm,show Real.sqrt (n.n x) * ‖v‖ = 1 from hv,mul_one]
  refine ⟨curvature n x y,?_,?_⟩
  · intro s
    rw [hp.curvature_eq hn,path,hz,rescaleOrbit]
  rw [localJ_eq (h.inner.trans hR) (hy.trans_lt hR) he]
  simpa only [hd] using hp.scaled he

#print axioms unfocal_of_sign
#print axioms InteriorShot.fieldAt
end Helmholtz.Simple.Upper.Incoming.Boundary
end
