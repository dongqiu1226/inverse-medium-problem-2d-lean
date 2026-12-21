import Helmholtz.P1S6CompactTests
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! Lemma 6.3, lines 2513–2555. Class C. The actual free differential expression on smooth compact tests is supported in the same disk and commutes with conjugation. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open InnerProductSpace Laplacian Filter

def kinetic (t : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  -(t^2:ℝ) • (Δ f z) - f z

theorem kinetic_cont (t : ℝ) (f : CompactTest) : Continuous (kinetic t f.val) := by
  have hc := (contDiff_infty.mp f.property.1 2).continuous_iteratedFDeriv le_rfl
  have hd : Continuous (Δ (f.val : ℂ → ℂ)) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    exact ((continuous_eval_const _).comp hc).add ((continuous_eval_const _).comp hc)
  exact ((continuous_const (y:=-(t^2:ℝ))).smul hd).sub f.val.continuous

theorem kinetic_zero (t : ℝ) (f : CompactTest) {z : ℂ} (hz : 4 < ‖z‖) :
    kinetic t f.val z = 0 := by
  have hh : (f.val : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hz)] with y hy
    exact f.property.2 y hy
  have he := (laplacian_congr_nhds hh).eq_of_nhds
  rw [laplacian_const,Pi.zero_apply] at he
  rw [kinetic,he,smul_zero,f.property.2 z hz,sub_zero]

def conjugated (f : CompactTest) : CompactTest :=
  ⟨⟨Complex.conjCLE ∘ f.val, Complex.conjCLE.continuous.comp f.val.continuous⟩,
    (Complex.conjCLE.contDiff.comp f.property.1), fun z hz => by
      change conj (f.val z) = 0
      rw [f.property.2 z hz,map_zero]⟩

theorem kinetic_conj (t : ℝ) (f : CompactTest) (z : ℂ) :
    kinetic t (conjugated f).val z = conj (kinetic t f.val z) := by
  change kinetic t (Complex.conjCLE ∘ f.val) z = Complex.conjCLE (kinetic t f.val z)
  rw [kinetic,kinetic,laplacian_CLE_comp_left,Function.comp_apply,Function.comp_apply,
    map_sub,map_smul]

def kineticDisk (t : ℝ) (f : CompactTest) : C(Disk,ℂ) :=
  ⟨fun y => kinetic t f.val (coordinates y),(kinetic_cont t f).comp coordinates.continuous⟩

def freeDifferential (t : ℝ) (f : CompactTest) := embed area (kineticDisk t f)

#print axioms kinetic_cont
#print axioms kinetic_zero
#print axioms kinetic_conj
#print axioms freeDifferential
end Helmholtz.Instability.P1HS

