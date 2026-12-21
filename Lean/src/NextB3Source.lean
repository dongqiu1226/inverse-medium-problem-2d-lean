import NextB3Repeat
import P1S5ChordLift

/-! One fan and one choice of scalar fields on the punctured disk.
The choice of inverse is immaterial. Both amplitudes are generated
by the polar transport formula with the prescribed flat initial data. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration.BTwo.Ge (NearC)
open Helmholtz.Concentration.P1S5Geometry (polar_coordinates asNumber)
open Helmholtz.Simple.OpticalWKB (angular flat)
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1800000

def field (y : Plane) (r R : ℝ) := {z : Plane | r < ‖z-y‖ ∧ ‖z‖ < R}

theorem field_open (y : Plane) (r R : ℝ) : IsOpen (field y r R) :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt continuous_norm continuous_const)

structure Source (n : Medium) (y : Plane) (r R : ℝ) where
  X : ChartMap
  T : ℝ
  region : Set Coordinates
  small : 0 < r
  inner : 1+2*r < ‖y‖
  outer : 2*‖y‖-1 < R
  time : ‖y‖-1 < T
  launch : Fan n.n X y T
  domain_open : IsOpen region
  start : ∀ p ∈ region, r < p.1 ∧ p.1 < T
  image : ∀ p ∈ region, X p.1 p.2 ∈ field y r R
  onto : ∀ z ∈ field y r R, ∃ p ∈ region, X p.1 p.2 = z
  unique : ∀ p ∈ region, ∀ q ∈ region, X p.1 p.2 = X q.1 q.2 →
    p.1 = q.1 ∧ ∃ d, Repeats d X ∧ p.2 = q.2+d
  collar : ∀ u, r < u → 1+u < ‖y‖ → ∀ θ, (u,θ) ∈ region
  noFocus : ∀ p ∈ region, ∀ t ∈ Icc r p.1, angular X t p.2 ≠ 0
  smooth : ∀ p ∈ region, ∀ t ∈ Icc r p.1, ChartC 4 X t p.2
  index : ∀ p ∈ region, ∀ t ∈ Icc r p.1, NearC 3 n.n (X t p.2)

variable {n : Medium} {y z : Plane} {r R u θ : ℝ}
namespace Source
variable (p : Source n y r R)

def J := angularDensity n.n p.X
open Classical in
def back (z : Plane) : Coordinates :=
  if z ∈ field y r R then Classical.epsilon
    (fun q : Coordinates => q ∈ p.region ∧ p.X q.1 q.2 = z) else (0,0)

def timeField := polarTime p.back
def lead := pullPolar p.back (principal p.J)
def correct := pullPolar p.back (secondary p.J r)

theorem selected (hz : z ∈ field y r R) :
    p.back z ∈ p.region ∧ p.X (p.back z).1 (p.back z).2 = z :=
  by
    rw [back,if_pos hz]
    exact Classical.epsilon_spec (p.onto z hz)

theorem value (hp : (u,θ) ∈ p.region) :
    p.timeField (p.X u θ) = u ∧
    p.lead (p.X u θ) = principal p.J u θ ∧
    p.correct (p.X u θ) = secondary p.J r u θ := by
  let q := p.back (p.X u θ)
  obtain ⟨hq,he⟩ := p.selected (p.image _ hp)
  obtain ⟨ht,d,hd,hθ⟩ := p.unique _ hq _ hp he
  change q.1 = u at ht
  change q.2 = θ+d at hθ
  change q.1 = u ∧ principal p.J q.1 q.2 = _ ∧ secondary p.J r q.1 q.2 = _
  rw [ht,hθ]
  exact ⟨rfl,(hd.density n.n).both _ _ _⟩

theorem trace (hp : (u,θ) ∈ p.region) :
    Coincide (polarValue p.X p.timeField) flat u θ ∧
    Coincide (polarValue p.X p.lead) (principal p.J) u θ ∧
    Coincide (polarValue p.X p.correct) (secondary p.J r) u θ := by
  have h : ∀ᶠ q in 𝓝 (u,θ), q ∈ p.region := p.domain_open.mem_nhds hp
  exact ⟨h.mono fun q hq => (p.value (u:=q.1) (θ:=q.2) hq).1,
    h.mono fun q hq => (p.value (u:=q.1) (θ:=q.2) hq).2.1,
    h.mono fun q hq => (p.value (u:=q.1) (θ:=q.2) hq).2.2⟩

theorem cone (h : r < ‖z-y‖) (h' : 1+‖z-y‖ < ‖y‖) :
    ∃ θ, p.X ‖z-y‖ θ = z ∧ (‖z-y‖,θ) ∈ p.region := by
  let α := (asNumber (z-y)).arg
  have ht : ‖z-y‖ < p.T := by linarith [p.time]
  refine ⟨α,?_,p.collar _ h h' α⟩
  have he := (p.launch.flat_near n.exterior ⟨p.small.trans h,ht⟩ h' α).self_of_nhds.1
  change p.X ‖z-y‖ α = flatCone y ‖z-y‖ α at he
  rw [he,flatCone,show ‖z-y‖ • Helmholtz.Concentration.direction α = z-y from
    polar_coordinates _]
  abel

theorem free (h : r < ‖z-y‖) (h' : 1+‖z-y‖ < ‖y‖) :
    p.timeField z = ‖z-y‖ ∧ p.lead z = flatPrincipal ‖z-y‖ ∧
      p.correct z = flatSecondary ‖z-y‖ := by
  obtain ⟨θ,he,hp⟩ := p.cone h h'
  obtain ⟨ha,hb⟩ := p.launch.coefficients n.exterior p.small ⟨h.le,(p.start _ hp).2⟩ h' θ
  have hv := p.value hp
  rw [he,J,ha,hb] at hv
  exact hv

theorem local_fields (hp : (u,θ) ∈ p.region) :
    NearC 4 p.timeField (p.X u θ) ∧ NearC 3 p.lead (p.X u θ) ∧
    NearC 1 p.correct (p.X u θ) := by
  obtain ⟨hr,hu⟩ := p.start _ hp
  have hc : 1+r < ‖y‖ := by linarith [p.small,p.inner]
  have ht : r ∈ Ioc (0:ℝ) u := ⟨p.small,hr.le⟩
  obtain ⟨Q,hQ,hv,hφ,_,_,ha,hb,_⟩ := p.launch.local_construction n.exterior ht hu hc
    (p.noFocus _ hp) (p.smooth _ hp) (p.index _ hp)
  have hh : ∀ᶠ x in 𝓝 (p.X u θ), Q x ∈ p.region :=
    hQ.1.at_point.continuousAt.eventually (p.domain_open.mem_nhds (by rw [hQ.value]; exact hp))
  refine ⟨hφ.congr ?_,ha.congr ?_,hb.congr ?_⟩
  · filter_upwards [hh,hv] with x hx he
    have h₁ := (p.value (u:=(Q x).1) (θ:=(Q x).2) hx).1
    rw [he] at h₁
    exact h₁
  · filter_upwards [hh,hv] with x hx he
    have h₁ := (p.value (u:=(Q x).1) (θ:=(Q x).2) hx).2.1
    rw [he] at h₁
    exact h₁
  filter_upwards [hh,hv] with x hx he
  have h₁ := (p.value (u:=(Q x).1) (θ:=(Q x).2) hx).2.2
  rw [he] at h₁
  exact h₁

theorem regular (hz : z ∈ field y r R) :
    NearC 4 p.timeField z ∧ NearC 3 p.lead z ∧ NearC 1 p.correct z := by
  obtain ⟨⟨u,θ⟩,hp,he⟩ := p.onto _ hz
  exact he ▸ p.local_fields hp

end Source
#print axioms Source.value
#print axioms Source.free
#print axioms Source.regular
end Helmholtz.Simple.Upper.Defect.Cone
end
