import FinishB1Polar
import NextB1Ready
import HourBGeometry

/-! Lemmas 5.2 and 5.3. Supply the actual one-lap lift and the
Santaló formula for the normalized curves of a single simple metric.
For the two-medium estimate the only geometric formula retained as a
parameter is the ordinary one-metric incoming Liouville identity. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior (Param media media_spec covers)
open Helmholtz.WFB1.Jacobi (FieldAt)
open Helmholtz.WFB1.Rays (gauss)
open Helmholtz.Simple.PhaseLift (tangent)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint freeShort)
open Helmholtz.Simple.OpticalComparison (opticalL2 period)
open scoped Real ContDiff unitInterval
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {n m : Medium} {b R γ : ℝ}

theorem actual_lens (H : SantaloIdentity) (hn : ContDiff ℝ 4 n.n)
    (d : SimpleDisc n R) (hb : 1 < b) (hR : b < R) :
    Rigidity.RayData b n.n (turn b n) (normalized b n) ∧
    Rigidity.SantaloFormula b n.n (normalized b n) := by
  have h := Pencil.smooth d hn
  have hd := smaller d hb.le hR.le
  have ho : OpticalRays {n} b (actualFlow b) (actualExit b) :=
    physical_flow hb (by rintro _ rfl; exact hd)
  obtain ⟨T,ht⟩ := Pencil.exit_bounded h hb hR
  have ha := ((Pencil.change_of_measure H d hn hb hR).bounded ht).area
  exact ⟨⟨collar n b,h.away hb hR,normalized_lens hb hd (h.exit hb hR)⟩,
    santalo_normalized ho (mem_singleton _) ha⟩

theorem lemma_5_3 (H : SantaloIdentity) (hb : 1 < b) (hR : b < R)
    (hn : ContDiff ℝ 4 n.n) (dn : SimpleDisc n R)
    (hm : ContDiff ℝ 4 m.n) (dm : SimpleDisc m R) :
    2*π*‖opticalL2 n b - opticalL2 m b‖^2 ≤
      PhaseLift.energy (period b) (tangent (Rigidity.time b n.n - Rigidity.time b m.n)) := by
  obtain ⟨xn,sn⟩ := actual_lens H hn dn hb hR
  obtain ⟨xm,sm⟩ := actual_lens H hm dm hb hR
  exact Rigidity.rigidity_L2 hb xn xm sn sm

theorem Collar.rigidity (d : Collar hs γ) (H : SantaloIdentity) (a k : Param S) :
    2*π*‖opticalL2 (media hs a) (1+γ) - opticalL2 (media hs k) (1+γ)‖^2 ≤
      PhaseLift.energy (period (1+γ)) (tangent (Rigidity.time (1+γ) (media hs a).n -
        Rigidity.time (1+γ) (media hs k).n)) :=
  lemma_5_3 H (by linarith [d.pos]) (by linarith [d.pos])
    (media_spec hs a).2.2.1 (d.simple a) (media_spec hs k).2.2.1 (d.simple k)

theorem Collar.rigidity_area (d : Collar hs γ) (H : SantaloIdentity)
    (hn : n ∈ S) (hm : m ∈ S) :
    2*π*(∫ x in ball (0:Plane) (1+γ), (Real.sqrt (n.n x)-Real.sqrt (m.n x))^2) ≤
      PhaseLift.energy (period (1+γ)) (tangent (Rigidity.time (1+γ) n.n - Rigidity.time (1+γ) m.n)) := by
  obtain ⟨a,rfl⟩ := covers hs hn
  obtain ⟨k,rfl⟩ := covers hs hm
  have h := d.rigidity H a k
  rw [← Rigidity.optical_contrast] at h
  exact h

/-- Uniform lower and upper bounds on the physical leading amplitude
on the union of the separated boundary pairs and the closed unit
disk times the source circle. The chosen strip may be narrowed. -/
def leadingValue (n : Medium) (x y : Plane) := (Real.sqrt (8*π*spreading n y x))⁻¹

theorem amp_bounds {x y : Plane} {c C : ℝ} (hc : 0 < c)
    (h₁ : c ≤ spreading n y x) (h₂ : spreading n y x ≤ C) :
    (Real.sqrt (8*π*C))⁻¹ ≤ leadingValue n x y ∧
    leadingValue n x y ≤ (Real.sqrt (8*π*c))⁻¹ := by
  have h₀ : 0 < spreading n y x := hc.trans_le h₁
  unfold leadingValue
  exact ⟨inv_anti₀ (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₂ (by positivity))),
    inv_anti₀ (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₁ (by positivity)))⟩

theorem Collar.lemma_5_2_geometry (d : Collar hs γ) (hne : S.Nonempty)
    (hJ : JacobiSignFormula) {ρ : ℝ} (hρ : 0 < ρ) (hγ : ρ ≤ γ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n ∈ S,
      freeShort (boundaryPoint (1+γ)) ρ (Rigidity.time (1+γ) n.n) ∧
      ∀ x y : Plane, ‖y‖ = 1+γ →
        ((‖x‖ = 1+γ ∧ ρ ≤ dist x y) ∨ ‖x‖ ≤ 1) →
        spreading n x y = spreading n y x ∧
        localJ (1+3*γ) n y x = spreading n y x ∧
        0 < spreading n y x ∧ c ≤ leadingValue n x y ∧ leadingValue n x y ≤ C := by
  have p := d.polar hJ (d.jets hne)
  obtain ⟨u,v,hu,hv,h⟩ := p.bounds
  have hb : 1 < 1+γ := by linarith [d.pos]
  have hr : 1+γ < 1+3*γ := by linarith [d.pos]
  have h₀ := d.pos
  refine ⟨(Real.sqrt (8*π*(v*(2*(1+γ)))))⁻¹,(Real.sqrt (8*π*(u*ρ)))⁻¹,
    by positivity,by positivity,?_⟩
  intro n hn
  refine ⟨common_strip hb n (by linarith),?_⟩
  intro x y hy hx
  have hx' : ‖x‖ ≤ 1+γ := hx.elim (fun he => he.1.le) (fun he => he.trans hb.le)
  have hd : ρ ≤ ‖y-x‖ := by
    rcases hx with hx|hx
    · rw [norm_sub_rev,← dist_eq_norm]; exact hx.2
    exact (show ρ ≤ ‖y‖-‖x‖ by linarith).trans (norm_sub_norm_le _ _)
  have he : y ≠ x := sub_ne_zero.mp (norm_pos_iff.mp (hρ.trans_le hd))
  have hxy := h n hn y x (hy.trans_lt hr).le (hx'.trans hr.le) he
  have hlo := (mul_le_mul_of_nonneg_left hd hu.le).trans hxy.1
  have hup := hxy.2.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le y x).trans (show ‖y‖+‖x‖ ≤ 2*(1+γ) by linarith)) hv.le)
  have hp : 0 < u*ρ := mul_pos hu hρ
  refine ⟨?_,localJ_eq (hy.trans_lt hr) (hx'.trans_lt hr) he,
    hp.trans_le hlo,amp_bounds hp hlo hup⟩
  obtain ⟨a,rfl⟩ := covers hs hn
  have pair : ValidPair (media hs a) (1+3*γ) x y :=
    ⟨p.simple a,hx'.trans hr.le,(hy.trans_lt hr).le⟩
  exact pair.spread_symm (media_spec hs a).2.2.1

/-- The same affine segment calibrates the travel time on every nested
disk containing both endpoints. The kernel is zero on the diagonal.
The Jacobi IVP is only asserted for two different endpoints. -/
def CommonLens (s : Survey) (S : Set Medium) (R : ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n ∈ S,
    (∀ r : ℝ, 1 ≤ r → r ≤ R → SimpleDisc n r) ∧
    (∀ r : ℝ, 1 ≤ r → r < R → ∀ x y : Plane, ‖x‖ ≤ r → ‖y‖ ≤ r →
      OpticalVariation.distance r x y n.n = distance n x y) ∧
    ∀ x y : Plane, ‖x‖ ≤ s.b → ‖y‖ ≤ s.b →
      s.j n x y = s.j n y x ∧
      (x = y → s.j n x y = 0) ∧
      (x ≠ y → s.j n x y = spreading n x y ∧
        FieldAt (OpticalVariation.distance s.b x y n.n) (curvature n x y) (s.j n x y) ∧
        (∀ t : I, curvature n x y t = gauss n (path n x y t)) ∧
        0 < s.j n x y ∧ c * ‖x-y‖ ≤ s.j n x y ∧ s.j n x y ≤ C * ‖x-y‖)

theorem Collar.common_lens (d : Collar hs γ) (hne : S.Nonempty)
    (hJ : JacobiSignFormula) {s : Survey} (hb : s.b = 1+γ)
    (hj : s.j = localJ (1+3*γ)) : CommonLens s S (1+4*γ) := by
  have p := d.polar hJ (d.jets hne)
  obtain ⟨c,C,hc,hC,hu⟩ := p.bounds
  have h₁ : s.b < 1+3*γ := by linarith [d.pos]
  have h₂ : s.b < 1+4*γ := by linarith [d.pos]
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn
  have hcomp := hu n hn
  obtain ⟨a,rfl⟩ := covers hs hn
  have hreg := (media_spec hs a).2.2.1
  have hgeom := Pencil.smooth (d.simple a) hreg
  refine ⟨fun _ hr ht => smaller (d.simple a) hr ht,?_,?_⟩
  · intro r hr ht x y hx hy
    exact hgeom.minimum hr ht (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
  intro x y hx hy
  have hxp := hx.trans_lt h₁
  have hyp := hy.trans_lt h₁
  have pair : ValidPair (media hs a) (1+3*γ) x y := ⟨p.simple a,hxp.le,hyp.le⟩
  rw [hj]
  refine ⟨localJ_symmetric (p.simple a) hreg x y,?_,?_⟩
  · intro he
    exact indicator_of_notMem
      (show (x,y) ∉ openSeparated (1+3*γ) from fun h => h.2.2 he) _
  intro he
  have hmin := hgeom.minimum (s.hd.trans s.hb).le h₂
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
  have hbound := hcomp x y hxp.le hyp.le he
  rw [localJ_eq hxp hyp he,hmin]
  exact ⟨rfl,pair.scaled he,pair.curvature_eq hreg,
    (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr he))).trans_le hbound.1,hbound⟩

#print axioms lemma_5_3
#print axioms Collar.rigidity_area
#print axioms Collar.lemma_5_2_geometry
#print axioms Collar.common_lens
end Helmholtz.Simple.Upper.Incoming.Boundary
end
