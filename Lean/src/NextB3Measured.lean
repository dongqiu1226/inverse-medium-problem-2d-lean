import NextB3Physical

/-! Common polar and observed source. The final bound on the Jacobi
density is obtained from comparability of the Volterra solution. The
angular kernel is measurable even across the part removed at the pole. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.Upper.Incoming (MeasuredAtlas)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming.Boundary.Jets (Comparable)
open Helmholtz.Simple.PhaseLift (Pair)
open Helmholtz.Simple.OpticalWKB (angular leading)
open MeasureTheory Filter Set Metric Shell
open scoped Real ContDiff Topology
set_option maxHeartbeats 2000000

variable {s : Survey} {g : Layout s} {S : Set Medium}
  {n : Medium} {H : Profile} {A c C t θ u : ℝ}

structure Recorded (g : Layout s) (n : Medium) (A c C : ℝ) where
  fan : ∀ t, Source n (pole s t) g.r g.R
  geometry : SmoothDisk n g.R
  smooth : ContDiff ℝ 4 n.n
  rays : ∀ t, OrbitLaw n (pole s t) (fan t).X
  curvature : ∀ t u θ, 0 < u → u < (fan t).T → ‖(fan t).X u θ‖ ≤ s.b →
    JacobiEquation n (fan t).X u θ
  density : Comparable n s.b c C
  selected : ∀ x y, ‖x‖ ≤ s.b → ‖y‖ ≤ s.b → x ≠ y → s.j n x y = spreading n x y
  bound : ∀ t, RawBounds (fan t) g.Z A
  correct : ∀ x t, s.correct n x t = ((fan t).beam (g.crop t)).b x

namespace Recorded
variable (p : Recorded g n A c C)

def beam (t : ℝ) := (p.fan t).beam (g.crop t)

theorem size (g : Layout s) : s.b < g.R := by
  linarith [s.hb,s.hd,g.collar,g.chart]

theorem base_large (s : Survey) (t : ℝ) : 1 ≤ ‖pole s t‖ := by
  rw [pole_norm]
  exact (s.hd.trans s.hb).le

theorem valid (hz : ‖(p.fan t).X u θ‖ ≤ s.b) :
    ValidPair n g.R (pole s t) ((p.fan t).X u θ) :=
  ⟨p.geometry.simple,(pole_norm s t).le.trans (size g).le,hz.trans (size g).le⟩

theorem density_eq {b : Beam}
    (hp : PolarBeam b n (pole s t) (p.fan t).X (p.fan t).T g.r u θ)
    (hz : ‖(p.fan t).X u θ‖ ≤ s.b) :
    s.j n (pole s t) ((p.fan t).X u θ) = jacobian n (p.fan t).X θ u := by
  rw [p.selected _ _ (pole_norm s t).le hz ((p.rays t).not_base
    (hp.start.1.trans_le hp.start.2) (base_large s t) (p.valid hz))]
  exact (p.rays t).density (base_large _ _) p.smooth (p.valid hz) hp
    (p.curvature _ _ _ (hp.start.1.trans_le hp.start.2) hp.endTime hz)

theorem far_value {x : Plane} (hx : ‖x‖ ≤ s.b) (hd : g.r < ‖x-pole s t‖) :
    (p.beam t).a x = (Real.sqrt (8*π*s.j n (pole s t) x))⁻¹ := by
  have hz : x ∈ field (pole s t) g.r g.Z := ⟨hd,by linarith [g.collar,s.hd,s.hb]⟩
  obtain ⟨u,θ,rfl,hp⟩ := (p.fan t).chart (g.crop t) hz
  rw [p.density_eq hp hx]
  exact hp.amplitude

theorem near_value {x : Plane} (hd : ‖x-pole s t‖ ≤ g.r) : (p.beam t).a x = 0 := by
  have hx : x ∉ field (pole s t) g.r g.R := fun hh => hd.not_gt hh.1
  have he : (p.fan t).X 0 = fun _ => pole s t :=
    funext fun θ => ((p.fan t).launch θ).2.1
  simp [beam,Source.beam,Source.covered,Source.lead,pullPolar,Source.back,hx,
    Helmholtz.Paper.WKB.principal,scaleField,leading,Source.J,angularDensity,angular,he]

theorem measurable (hj : Measurable (Function.uncurry (s.j n)))
    (hb : Measurable (Function.uncurry (s.correct n))) :
    Measurable (fun z : Pair => (p.beam z.2).a (pole s z.1)) ∧
    Measurable (fun z : Pair => (p.beam z.2).b (pole s z.1)) := by
  have hc : Continuous (pole s) := (Incoming.smooth_boundary s.b).continuous
  have h₁ : Continuous (fun z : Pair => pole s z.1) := hc.comp continuous_fst
  have h₂ : Continuous (fun z : Pair => pole s z.2) := hc.comp continuous_snd
  have hm : Measurable (fun z : Pair => s.j n (pole s z.2) (pole s z.1)) :=
    hj.comp (h₂.prodMk h₁).measurable
  have hφ : Measurable (fun z : Pair => (Real.sqrt
      (8*π*s.j n (pole s z.2) (pole s z.1)))⁻¹) := by fun_prop
  have hs : MeasurableSet {z : Pair | g.r < ‖pole s z.1-pole s z.2‖} :=
    (isOpen_lt continuous_const (h₁.sub h₂).norm).measurableSet
  constructor
  · have he : (fun z : Pair => (p.beam z.2).a (pole s z.1)) =
        {z : Pair | g.r < ‖pole s z.1-pole s z.2‖}.indicator
          (fun z => (Real.sqrt (8*π*s.j n (pole s z.2) (pole s z.1)))⁻¹) := by
      funext z
      by_cases h : g.r < ‖pole s z.1-pole s z.2‖
      · rw [indicator_of_mem (show z ∈ {z : Pair | g.r < ‖pole s z.1-pole s z.2‖} from h)]
        exact p.far_value (pole_norm _ _).le h
      rw [indicator_of_notMem (show z ∉ {z : Pair | g.r < ‖pole s z.1-pole s z.2‖} from h)]
      exact p.near_value (le_of_not_gt h)
    rw [he]
    exact hφ.indicator hs
  have he : (fun z : Pair => (p.beam z.2).b (pole s z.1)) =
      fun z => s.correct n (pole s z.1) z.2 := funext fun z => (p.correct _ _).symm
  rw [he]
  exact hb.comp (h₁.prodMk continuous_snd).measurable

theorem matched (l : Limits g H A) (hC : 0 < C)
    (hj : Measurable (Function.uncurry (s.j n)))
    (hb : Measurable (Function.uncurry (s.correct n))) :
    MatchedRays (p:=p.beam) (fun t => l.panel (p.bound t)) (C*(2*s.b)) := by
  refine ⟨?_,?_,?_,p.measurable hj hb⟩
  · intro t u θ hp hz
    exact (p.rays t).minimum (hp.start.1.trans_le hp.start.2)
      (pole_norm s t) (s.hd.trans s.hb) (size g) hz p.geometry
  · intro t u θ hp hz
    change ‖(p.fan t).X u θ‖ = s.b at hz
    have hu := hp.start.1.trans_le hp.start.2
    refine ⟨p.curvature _ _ _ hu hp.endTime hz.le,?_⟩
    have hv := p.valid hz.le
    have he := (p.rays t).not_base hu (base_large s t) hv
    have h₁ := (p.density _ _ (pole_norm s t).le hz.le he).2
    have h₂ := p.density_eq hp hz.le
    rw [p.selected _ _ (pole_norm s t).le hz.le he] at h₂
    have hh : ‖pole s t-(p.fan t).X u θ‖ ≤ 2*s.b :=
      (norm_sub_le _ _).trans (by rw [hz,pole_norm]; linarith)
    exact h₂.symm.le.trans (h₁.trans (mul_le_mul_of_nonneg_left hh hC.le))
  intro t u θ hp hz
  refine ⟨p.density_eq hp (hz.trans (s.hd.trans s.hb)).le,?_⟩
  rw [p.correct]
  exact hp.second.point

end Recorded

theorem measured (g : Layout s) (hr : Relations H) (hs : HankelSymbol H) (hd : DiskFacts)
    (hA : 0 ≤ A) (hC : 0 < C)
    (p : ∀ n ∈ S, Nonempty (Recorded g n A c C))
    (hj : ∀ n ∈ S, Measurable (Function.uncurry (s.j n)))
    (hb : ∀ n ∈ S, Measurable (Function.uncurry (s.correct n))) :
    ∃ (a : Settings s) (d : Transport), Nonempty (MeasuredAtlas H s S a d) := by
  classical
  obtain ⟨l⟩ := limits_exist g hA hr hs hd
  let q := fun n hn => Classical.choice (p n hn)
  let zeroBeam : Beam := ⟨0,0,0,0,contDiff_const⟩
  let F := fun n => if hn : n ∈ S then (q n hn).beam else fun _ => zeroBeam
  have he (n : Medium) (hn : n ∈ S) : F n = (q n hn).beam := dif_pos hn
  have hp (n : Medium) (hn : n ∈ S) :
      ∃ panel : ∀ t, Panel s l.a l.d g.χ H l.K (4*A) (g.r/2) n (F n t) t,
        MatchedRays (p:=F n) panel (C*(2*s.b)) := by
    rw [he n hn]
    exact ⟨_,(q n hn).matched l hC (hj n hn) (hb n hn)⟩
  choose panel hpanel using hp
  have h₀ : 0 < s.b := zero_lt_one.trans (s.hd.trans s.hb)
  exact ⟨l.a,l.d,⟨⟨g.χ,F,l.K,4*A,g.r/2,C*(2*s.b),by positivity,l.sizes,panel,hpanel⟩⟩⟩

#print axioms Recorded.matched
#print axioms measured
end Helmholtz.Simple.Upper.Defect.Cone
end
