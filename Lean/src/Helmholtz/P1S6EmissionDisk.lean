import Helmholtz.P1S6EmissionCompose

/-! Lemma 6.3, lines 2513–2555. Class C. Restricting intermediate integration to a fixed physical disk is exact. Translation of the kernel along a ray does not move an incoming slice beyond the disk. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

open MeasureTheory Cutoff Complex
open scoped Real ComplexConjugate

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : E × E → ℝ} {χ : ContDiffBump (0:E)} {K : Mask E} {t : ℝ}

def weylKernel (t : ℝ) (a : Slice E) (x y : E) :=
  (((2*π:ℝ)^2)⁻¹ * (t^2)⁻¹ : ℝ) • atom t a x y

theorem weyl_symmetry (t : ℝ) (a : Slice E) (x y : E) :
    conj (weylKernel t a y x) = weylKernel t a x y := by
  rw [weylKernel,weylKernel,Complex.real_smul,Complex.real_smul,
    map_mul,Complex.conj_ofReal,atom_symmetry]

theorem weyl_cont (hs : Active a) (ha : Continuous a) (ht : 0 < t)
    (hk : Realizes volume (density χ) K) :
    Continuous (Function.uncurry (weylKernel t (K t a))) := by
  change Continuous (fun p : E × E => (((2*π:ℝ)^2)⁻¹ * (t^2)⁻¹:ℝ) • atom t (K t a) p.1 p.2)
  simp only [hs.masked_atom ha ht hk]
  have hw : Continuous (fun p : E × E => (shield χ (p.2-p.1):ℂ) * atom t a p.1 p.2) :=
    ((Complex.continuous_ofReal.comp ((shield_cont χ).continuous.comp
      (continuous_snd.sub continuous_fst))).mul (hs.atom_cont ha t))
  exact (continuous_const (y:=(((2*π:ℝ)^2)⁻¹ * (t^2)⁻¹:ℝ))).smul hw

theorem mask_zero (hs : Active a) (ha : Continuous a) (ht : 0 < t)
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (x y : E) (hy : 4 < ‖y‖) : atom t (K t a) x y = 0 := by
  rw [hs.masked_atom ha ht hk]
  by_cases h : shield χ (y-x) = 0
  · rw [h,Complex.ofReal_zero,zero_mul]
  have hd : ‖x-y‖ ≤ 1/32 := (norm_sub_rev _ _).le.trans (shield_radius χ hr _ h)
  have he (ξ : E) : a (mid x y,ξ) = 0 := by
    by_contra h'
    have hm : Zone (mid x y) ξ := hs _ h'
    exact hy.not_ge (limits hm (middle hd).2).2.1
  simp [atom,he]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → E}

theorem disk_compose (hp : MeasurableEmbedding p)
    (hm : Measure.map p μ = volume.restrict (Metric.closedBall (0:E) 4))
    (hs : Active a) (ha : Continuous a) (ht : 0 < t)
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    {H g : E → ℂ} (hg : Continuous g) (hH : Away t H g)
    (x z : E) (hz : ‖z‖ ≤ 1) :
    (∫ y, weylKernel t (K t a) x (p y) * ((t^2:ℝ)⁻¹ • H (p y-z)) ∂μ) =
      (((2*π:ℝ)^2)⁻¹ : ℝ) • packet (shield χ) t a g x z := by
  let G (y : E) := atom t (K t a) x y * H (y-z)
  have hz' (y : E) (hy : y ∉ Metric.closedBall (0:E) 4) : G y = 0 := by
    unfold G
    rw [mask_zero hs ha ht hk hr _ _ (by simpa [Metric.mem_closedBall] using hy),zero_mul]
  have he : (∫ y, G (p y) ∂μ) = ∫ y, G y := by
    rw [← hp.integral_map G,hm]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hz'
  rw [← packet_eq hk hr ht hs ha hg hH x z hz,combined]
  change _ = ((2*π:ℝ)^2)⁻¹ • ((t^4:ℝ)⁻¹ • ∫ y, G y)
  rw [← he,← integral_smul,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [G,weylKernel,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]
  ring

#print axioms weyl_symmetry
#print axioms weyl_cont
#print axioms mask_zero
#print axioms disk_compose
end Emission
end Helmholtz.Instability.P1Flow

