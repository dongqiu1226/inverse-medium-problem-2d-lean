import HourSourceLimit

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Nontrapping (chart)
namespace Helmholtz.Instability.P1HS.Cone.Source
open P1Flow
local notation "Pt" => Helmholtz.Data.Plane

/-- Both conventions use i H₀⁽¹⁾/4 off the diagonal. The Bessel
    normalization at zero plays no role in a Lebesgue integral. -/
def SameHankel (B : ℂ → ℂ) (H : Radial.Profile) :=
  ∀ t : ℝ, 0 < t → B t = Complex.I/4 * H 0 t

variable {k : ℝ} {H : Radial.Profile} {B : ℂ → ℂ} {g : ℂ → ℂ} {F : DiskOp}

def row (B : ℂ → ℂ) (k : ℝ) (x : Disk) (z : ℂ) :=
  ((k⁻¹)^2:ℝ)⁻¹ • B ((‖coordinates x-z‖:ℂ)/((k⁻¹:ℝ):ℂ))

theorem row_eq (hb : SameHankel B H) (hk : 0 < k) (x : Disk) (y : Pt)
    (hy : y ≠ chart.symm (coordinates x)) :
    row B k x (chart y) = freeKernel H k (chart.symm (coordinates x)) y * (k:ℂ)^2 := by
  have hn : ‖coordinates x-chart y‖ = ‖y-chart.symm (coordinates x)‖ := by
    rw [← chart.symm.norm_map (coordinates x-chart y),map_sub,chart.symm_apply_apply,norm_sub_rev]
  have hp := mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  rw [row,hn,Complex.ofReal_inv,div_inv_eq_mul,mul_comm _ (k:ℂ),
    ← Complex.ofReal_mul,hb _ hp,inv_pow,inv_inv,Complex.real_smul,Complex.ofReal_pow,freeKernel]
  ring

theorem disk_solution (hb : SameHankel B H) (hk : 0 < k)
    (hr : Represents area F (radial coordinates k⁻¹ B))
    (hc : Continuous g) (hg : ∀ z, 1/2 < ‖z‖ → g z = 0)
    {f : Waves area} (hf : (f : Disk → ℂ) =ᵐ[area] fun y => g (coordinates y)) :
    (F f : Disk → ℂ) =ᵐ[area] fun x =>
      freeField H k (forcing k g) (chart.symm (coordinates x)) := by
  let a : C(Disk,ℂ) := ⟨fun y => g (coordinates y),hc.comp coordinates.continuous⟩
  have hfa : f = embed area a := Lp.ext (hf.trans (embed_ae area a).symm)
  rw [hfa]
  filter_upwards [hr a] with x hx
  rw [hx]
  change (∫ y, row B k x (coordinates y)*g (coordinates y) ∂area) = _
  rw [disk_change (row B k x) hg,freeField]
  apply integral_congr_ae
  have hne : ∀ᵐ y ∂(volume : Measure Pt), y ≠ chart.symm (coordinates x) := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with y hy
  rw [row_eq hb hk x y hy,forcing,mul_assoc]

theorem law (c : ClassicalFacts H) (ex : ExteriorExpansion)
    (hb : SameHankel B H) (hk : 0 < k)
    (hr : Represents area F (radial coordinates k⁻¹ B)) : FreeSourceLaw k F := by
  intro θ v g
  dsimp only
  intro hw hv ho hc hg he f hf
  have eq := scattered hw hv he
  obtain ⟨p,hp⟩ := existing ex hk hv ho hg eq
  have hv' := identify c hk hv ho hc hg eq
  constructor
  · rw [hv']
    exact disk_solution hb hk hr hc hg hf
  · convert hp using 1
    funext t
    rw [observed hk hg hf]
    have h := Acoustic.coefficient_limit hp t
    rw [hv'] at h
    exact tendsto_nhds_unique (limit c hk hc hg t) h

end Helmholtz.Instability.P1HS.Cone.Source
end
