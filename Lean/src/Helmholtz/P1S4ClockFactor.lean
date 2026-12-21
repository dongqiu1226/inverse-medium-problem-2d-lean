import Helmholtz.P1S4Clock
import Helmholtz.P1S4Functional

/-! Lemma 4.4, C. Exact positive-time factorization for the
adjoint kernel in the freezing argument, using a bounded clock
rather than differentiating an unbounded Schrödinger generator. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.P1S4Calculus
open Helmholtz.Interfaces Helmholtz.P1S4Evolution
open scoped ContDiff SchwartzMap
namespace Helmholtz.P1S4Profile

variable {χ : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)}

theorem Clock.point {h : ℝ} (H : Clock χ q g) (hh : 0 < h) (s : ℝ)
    {z : ℂ} (hz : z = (z.re:ℂ)) :
    time χ h (-h*s) z = z * (character s (q z.re) * g z.re) := by
  rw [time,H.scaled]
  by_cases he : χ (energy z) = 0
  · change χ (z.re⁻¹-1) = 0 at he
    simp only [energy,he,Complex.ofReal_zero,mul_zero]
  have hs : z.re⁻¹ - 1 ∈ tsupport χ := subset_tsupport χ he
  have hp : 0 < z.re⁻¹ - 1 := H.data.positive hs
  have hn : z.re ≠ 0 := by
    intro hn
    norm_num [hn] at hp
  have hz' : (z.re:ℂ) ≠ 0 := by exact_mod_cast hn
  have hu : z * ((1+(z.re⁻¹-1):ℝ):ℂ) = 1 := by
    rw [show 1+(z.re⁻¹-1) = z.re⁻¹ by ring,Complex.ofReal_inv,hz,
      Complex.ofReal_re,mul_inv_cancel₀ hz']
  have ht : -(-h*s) * energy z / h = s*(z.re⁻¹-1) := by
    unfold energy
    field_simp
  rw [ht,H.active z.re hs,character,Complex.ofReal_mul,
    show (s:ℂ)*Complex.I*((z.re⁻¹-1:ℝ):ℂ) =
      (s:ℂ)*((z.re⁻¹-1:ℝ):ℂ)*Complex.I by ring]
  rw [mul_left_comm z,← mul_assoc z,hu,one_mul]
  rfl

theorem Clock.factor {A : Op} {h : ℝ} (H : Clock χ q g) (ha : IsSelfAdjoint A)
    (hh : 0 < h) (s : ℝ) :
    propagator A χ h (-h*s) = A * (wave (smooth A q) s * smooth A g) := by
  let f : ℂ → ℂ := fun z => character s (q z.re)
  let b : ℂ → ℂ := fun z => g z.re
  have hf : Continuous f := by unfold f character; fun_prop
  have hb : Continuous b := g.continuous.comp Complex.continuous_re
  rw [H.compose ha]
  refine (cfc_congr (a:=A) (f:=time χ h (-h*s)) (g:=fun z => z*(f z*b z))
    (fun z hz => H.point hh s (ha.mem_spectrum_eq_re hz))).trans ?_
  refine (cfc_mul id (fun z => f z*b z) A continuous_id.continuousOn
    (hf.mul hb).continuousOn).trans ?_
  rw [cfc_id ℂ A ha.isStarNormal,cfc_mul f b A hf.continuousOn hb.continuousOn]
  rfl

#print axioms Clock.point
#print axioms Clock.factor
end Helmholtz.P1S4Profile
end
