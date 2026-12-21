import FinishB3ETrace
import FinishB1Polar
import FinishB1Launch
import FinishB4Open

/-! Main.tex 1481–1495 and 1526–1541, large frequencies. The interior
and boundary remainders use a single field and one cutoff resolvent.
The choice of all constants precedes the medium and the frequency. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Radial (Profile)
open Helmholtz.Paper.WKB
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Interfaces.RayForms
open Helmholtz.Optimality.AngularParity.Disk.Wide (all_cuts)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound simple_open)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Incoming Incoming.Boundary Defect Defect.Cone Set
open scoped ContDiff Real
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {γ A : ℝ} {H : Profile}

theorem high_remainders (d : Boundary.Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (hp : LinearPeano) (hj : JacobiSignFormula)
    (hn : NormalVariationFormula) (hw : PolarJacobiFormula) (hl : SantaloIdentity)
    (c : ClassicalFacts H) (h₂ : TwoOrders H) (hG : Helmholtz.HourD.Geometry S)
    (hσ : Shell.HankelSymbol H) (hD : DiskFacts) :
    ∃ (q : Observation) (K C B : ℝ), 1 ≤ K ∧ 0 < C ∧ 0 < B ∧
      ∀ n ∈ S, ∀ k : ℝ, K ≤ k → Remainders d (canonicalObservationE c h₂ q) C B n k := by
  have polar := d.polar hj (d.jets hne)
  obtain ⟨δ,T,hδ,⟨cy⟩,⟨w⟩⟩ := (reference_bounds d hne hf).choose hne polar hn hw hl
    (d.launch (simple_open hp) hl)
  let s := instrument γ δ T d.pos hδ
  obtain ⟨o,a,p,K,q,hρ,he⟩ := recorded_chart cy w c.relations h₂ hσ hD
  change o.ρ = 4*(layout d).r at hρ
  obtain ⟨N,K',hN,hK',hcol⟩ := collar_uniform p h₂
  obtain ⟨M,C,hM,hC,hcuts⟩ := all_cuts c hG
  let v := (q.settings N).volume hC hM
  let E := traceCost s.b v.P v.A v.D
  let L := max 1 (max E v.error)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hL₁ : E ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL₂ : v.error ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hreg : ∀ n ∈ S, ContDiff ℝ 1 n.n := fun n hn => by simpa using contDiff_infty.mp (hf n hn).1 1
  refine ⟨o,max K K',L,max 1 v.cap,hK'.trans (le_max_right _ _),hL,
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n hn' k hk
  have h₁ := le_of_max_le_left hk
  have h₂' := le_of_max_le_right hk
  have hk₁ := hK'.trans h₂'
  have hk' := zero_lt_one.trans_le hk₁
  have hsrc := canonicalSourcesE c h₂ s o hreg hk'
  have hpatch : ∀ t, Defect.At (q.settings N) H (canonicalObservationE c h₂ o) n k t
      (q.field n k t) := by
    intro t
    exact Gluing.defect (a:=q.settings N) c (hankel_away c.relations h₂) hk₁
      q.disk q.radius hN.le le_rfl (hcol k h₂') q.outer (q.transport n hn' k h₁ t)
      (canonicalContinuousE c h₂ s o (hreg n hn') hk' t) (q.tail n hn' k h₁ t)
  obtain ⟨hm,_,hr⟩ := hcuts n hn'
  obtain ⟨R,hR⟩ := hr k hk₁
  have hc := Defect.correction c hk₁ hC hM hR hm.2.1 hsrc hn' hpatch
  have hv := Defect.interior_values hC hM (q.interior_values c h₂ hG hn' hk₁ h₁ N) hc
  obtain ⟨hB,hvol⟩ := volume_data hk₁ (w.edges n hn') hv
  have htr := recorded_trace (v:=v) (o':=canonicalObservationE c h₂ o) q he hn' hk₁ h₁
    le_rfl (w.edges n hn') (joint_green c h₂ hG hn' hk₁ s o).2 hc
  rw [hρ] at htr
  have hE : 0 ≤ E := by unfold E traceCost uniformCost; positivity
  exact ⟨⟨hB.1,fun x t => (hB.2 x t).trans (le_max_right _ _)⟩,
    hvol.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL₂ (inv_nonneg.mpr hk'.le)) (Real.sqrt_nonneg _)),
    htr.1,htr.2.trans (pow_le_pow_left₀ (div_nonneg hE hk'.le)
      (div_le_div_of_nonneg_right hL₁ hk'.le) 2)⟩

#print axioms high_remainders
end Helmholtz.Simple.Upper.Uniform
end
