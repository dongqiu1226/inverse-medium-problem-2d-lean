import CoFamilyResolvent
import CoSignedMollification

/-! Paper 179–181, 422–425, 429–441, 772. Take Z to be the prescribed
C¹ closure. One enlarged family contains every member of Z and all
of its signed regularizations for the entire small-h interval. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Paper.SmoothFamily
open Helmholtz.Concentration
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (NearBall LocalPotential)
open Helmholtz.WaveWindow.Control
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {N Z : Set Coef} {μ : Measure Plane} [IsProbabilityMeasure μ] {a D δ : ℝ}

open Helmholtz.Paper.SmoothRows (smoothAt rho)

theorem scale_radius {δ h : ℝ} (hd : 0 < δ) (hh : 0 < h)
    (ht : h ≤ δ^(1/rho)) : h^rho ∈ Icc (0:ℝ) δ := by
  have hp : 0 < rho := by norm_num [rho]
  refine ⟨Real.rpow_nonneg hh.le _,?_⟩
  have he := Real.rpow_le_rpow hh.le ht hp.le
  rwa [← Real.rpow_mul hd.le,one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one] at he

theorem closed_family_at_scale (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (ha : 0 < a) (hc : LimitCompact Z Z)
    (hz : ∀ n ∈ Z, (FirstBound n D ∧ flatOutside n 1) ∧
      (∀ x, a ≤ n x) ∧ LocalPotential n) :
    ∃ (G : Set Coef) (H : ℝ), 0 < H ∧ Z ⊆ G ∧
      (∀ n ∈ Z, ∀ h ∈ Ioc (0:ℝ) H, smoothAt μ n h ∈ G) ∧
      LimitCompact G G ∧ ∀ n ∈ G, Eligible (min a 1 / 2) n ∧ LocalThree n := by
  have hp : ∀ n ∈ Z, (FirstBound n D ∧ flatOutside n 1) ∧
      (∀ x, min a 1 ≤ n x) ∧ LocalPotential n :=
    fun n hn ↦ ⟨(hz n hn).1,fun x ↦ (min_le_left _ _).trans ((hz n hn).2.1 x),
      (hz n hn).2.2⟩
  obtain ⟨δ,hδ,h₁,h₂,h₃,_⟩ := common_family hμ (lt_min ha zero_lt_one)
    (min_le_right _ _) hc hc (fun n h ↦ (hz n h).1) hp
  refine ⟨thickening μ Z δ,δ^(1/rho),by positivity,h₁,?_,h₂,h₃⟩
  exact fun n hn h hh ↦ ⟨n,hn,h^rho,scale_radius hδ hh.1 hh.2,rfl⟩

#print axioms scale_radius
#print axioms closed_family_at_scale
end Helmholtz.Paper.SmoothFamily
end
