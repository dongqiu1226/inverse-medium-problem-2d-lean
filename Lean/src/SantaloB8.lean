import MeasureB8
import NextB1FromInside
import HourBEntrance

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.SantaloB8
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Helmholtz.Simple.Rigidity (arc_distinct circulation)
open MeasureB8 (openTimes InverseSantalo)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable {b : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {q r : ℝ × ℝ} {t s : ℝ}

theorem boundary_inj (hb : 1 < b) :
    InjOn (boundaryPoint b) (Ico 0 (2*π*b)) := by
  have sep (a c : ℝ) (ha : a ∈ Ico 0 (2*π*b)) (hc : c ∈ Ico 0 (2*π*b)) (h : a < c) :
      boundaryPoint b a ≠ boundaryPoint b c := by
    have ht : c-a ∈ Ioo (0:ℝ) (circulation b) :=
      ⟨sub_pos.mpr h,(sub_le_self c ha.1).trans_lt hc.2⟩
    have hn := arc_distinct (zero_lt_one.trans hb) ht a
    rw [show a+(c-a) = c by ring] at hn
    exact hn
  intro a ha c hc he
  rcases lt_trichotomy a c with h|h|h
  · exact False.elim (sep a c ha hc h he)
  · exact h
  exact False.elim (sep c a hc ha h he.symm)

theorem no_earlier (hb : 1 < b) (hn : ContDiff ℝ 2 n.n)
    (hq : incomingPath n b q (u n q,τ n q)) (hr : incomingPath n b r (u n r,τ n r))
    (ht : t ∈ Ioo 0 (τ n q)) (hs : s ∈ Ioo 0 (τ n r))
    (he : u n q t = u n r s) : ¬ t < s := by
  intro h
  have hq' := translate_sol hq.1 t
  have hr' := translate_sol hr.1 s
  have hh := phase_uniqueness hn hq'.2 hr'.2 (hq'.1.trans (he.trans hr'.1.symm))
  have hstart := congrFun hh (-t)
  change u n q (t + -t) = u n r (s + -t) at hstart
  have hq₀ : u n q 0 = (b • radial (q.1/b),entryVelocity b q) := hq.1.1
  rw [add_neg_cancel,← sub_eq_add_neg,hq₀] at hstart
  have hi := hr.2.2.2.1 (s-t) ⟨sub_pos.mpr h,(sub_lt_self s ht.1).trans hs.2⟩
  change ‖(u n r (s-t)).1‖ < b at hi
  rw [← hstart] at hi
  change ‖b • radial (q.1/b)‖ < b at hi
  rw [position_eq,boundary_radius (zero_lt_one.trans hb)] at hi
  exact lt_irrefl _ hi

theorem state_unique (hb : 1 < b) (hn : ContDiff ℝ 2 n.n)
    (hu : ∀ q ∈ incomingWindow b, incomingPath n b q (u n q,τ n q))
    (hq : q ∈ incomingWindow b) (hr : r ∈ incomingWindow b)
    (ht : t ∈ Ioo 0 (τ n q)) (hs : s ∈ Ioo 0 (τ n r))
    (he : u n q t = u n r s) : (q,t) = (r,s) := by
  have hq' := hu q hq
  have hr' := hu r hr
  have hts : t = s := le_antisymm
    (le_of_not_gt (no_earlier (u := u) (τ := τ) hb hn hr' hq' hs ht he.symm))
    (le_of_not_gt (no_earlier (u := u) (τ := τ) hb hn hq' hr' ht hs he))
  subst s
  have e₁ := translate_sol hq'.1 t
  have e₂ := translate_sol hr'.1 t
  have eq := phase_uniqueness hn e₁.2 e₂.2 (e₁.1.trans (he.trans e₂.1.symm))
  have hstart := congrFun eq (-t)
  change u n q (t + -t) = u n r (t + -t) at hstart
  have hq₀ : u n q 0 = (b • radial (q.1/b),entryVelocity b q) := hq'.1.1
  have hr₀ : u n r 0 = (b • radial (r.1/b),entryVelocity b r) := hr'.1.1
  rw [add_neg_cancel,hq₀,hr₀,position_eq,position_eq] at hstart
  have angleEq : q.1 = r.1 := boundary_inj hb hq.1 hr.1 (congrArg Prod.fst hstart)
  have velEq : entryVelocity b q = entryVelocity b r := congrArg Prod.snd hstart
  have momentumEq : q.2 = r.2 := by
    rw [← momentum_eq b q,← momentum_eq b r,angleEq,velEq]
  exact Prod.ext (Prod.ext angleEq momentumEq) rfl

def phase (n : Medium) (u : Rays) (p : (ℝ × ℝ) × ℝ) : Plane × ℝ :=
  let z := u n p.1 p.2
  (z.1,angle (Real.sqrt (n.n z.1) • z.2))

theorem read_velocity (hq : incomingPath n b q (u n q,τ n q))
    (ht : t ∈ Ioo 0 (τ n q)) :
    opticalV n (phase n u (q,t)).1 (phase n u (q,t)).2 = (u n q t).2 := by
  let z := u n q t
  have hv : n.n z.1 * ‖z.2‖^2 = 1 := hq.2.2.2.2 t ⟨ht.1.le,ht.2.le⟩
  have hp := Real.sqrt_pos.mpr (n.pos z.1)
  have hu : ‖Real.sqrt (n.n z.1) • z.2‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    have hsq : (Real.sqrt (n.n z.1) * ‖z.2‖)^2 = 1 := by
      rw [mul_pow,Real.sq_sqrt (n.pos _).le,hv]
    have hnn := mul_nonneg hp.le (norm_nonneg z.2)
    nlinarith
  change (Real.sqrt (n.n z.1))⁻¹ • radial (angle (Real.sqrt (n.n z.1) • z.2)) = z.2
  rw [(angle_spec hu).2,inv_smul_smul₀ hp.ne']

def angularVolume (n : Medium) (b : ℝ) :=
  ((diskArea b).prod ((volume : Measure ℝ).restrict (Ico 0 (2*π)))).withDensity
    (opticalDensity n)

theorem angular_normalization (n : Medium) (b : ℝ) :
    angularVolume n b = opticalVolume n b := by
  unfold angularVolume opticalVolume phaseMeasure circle
  rw [restrict_Ico_eq_restrict_Ioc]

/-- Direct single-metric Santaló formula in optical arclength. The map is
specified by the actual position and unit velocity, with no choice of
backward entrance or inverse time. -/
def DirectSantalo : Prop :=
  ∀ (n : Medium) (b : ℝ), 1 < b → SimpleDisc n b → ContDiff ℝ 4 n.n →
    ∀ (u : Rays) (τ : ExitTimes),
    (∀ q ∈ incomingWindow b, incomingPath n b q (u n q,τ n q)) →
    MeasurableSet (openTimes (τ n)) →
    let μ := ((incomingMeasure b).prod volume).restrict (openTimes (τ n))
    AEMeasurable (phase n u) μ ∧ Measure.map (phase n u) μ = angularVolume n b

theorem recover_chart (law : DirectSantalo) : InverseSantalo := by
  intro n b hb hd hn u τ Q P hu he ho hQ hP
  let μ := ((incomingMeasure b).prod volume).restrict (openTimes (τ n))
  let read := fun z : Plane × ℝ => (Q z.1 z.2,P z.1 z.2)
  have hm : Measurable read := hQ.prodMk hP
  obtain ⟨ha,hv⟩ := law n b hb hd hn u τ hu ho
  rw [angular_normalization] at hv
  change Measure.map (phase n u) μ = opticalVolume n b at hv
  have hin : ∀ᵐ q ∂incomingMeasure b, q ∈ incomingWindow b :=
    ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)
  have hin' : ∀ᵐ p ∂((incomingMeasure b).prod (volume : Measure ℝ)), p.1 ∈ incomingWindow b :=
    Measure.quasiMeasurePreserving_fst.ae hin
  have hleft : read ∘ phase n u =ᵐ[μ] id := by
    filter_upwards [ae_restrict_mem ho,ae_restrict_of_ae hin'] with p hp hq
    have ht : p.2 ∈ Ioo 0 (τ n p.1) := hp
    have hi : ‖(phase n u p).1‖ < b := (hu p.1 hq).2.2.2.1 p.2 ht
    obtain ⟨hq',ht',he'⟩ := he _ hi (phase n u p).2
    have hr : u n (Q (phase n u p).1 (phase n u p).2)
        (P (phase n u p).1 (phase n u p).2) = u n p.1 p.2 := by
      rw [he',read_velocity (u := u) (τ := τ) (hu p.1 hq) ht]
      rfl
    exact state_unique hb hd.2.1 hu hq' hq ht' ht hr
  change Measure.map read (opticalVolume n b) = μ
  rw [← hv,AEMeasurable.map_map_of_aemeasurable hm.aemeasurable ha,Measure.map_congr hleft,
    Measure.map_id]

#print axioms state_unique
#print axioms recover_chart
end Helmholtz.Simple.Upper.Incoming.Boundary.SantaloB8
end

