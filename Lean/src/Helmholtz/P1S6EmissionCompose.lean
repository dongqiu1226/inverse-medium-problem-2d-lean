import Helmholtz.P1S6EmissionUniform
import Helmholtz.P1S6EmissionSymbol

/-! Lemma 6.3, lines 2513–2555. Class C. Fubini for the compactly supported Weyl kernel times a free wave. Only the separated values of the wave enter. No smoothness at the singular diagonal is assumed. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

open MeasureTheory Complex Cutoff

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : E × E → ℝ} {χ : ContDiffBump (0:E)} {t : ℝ} {ρ : E → ℝ} {H g : E → ℂ}

def wave (t : ℝ) (g : E → ℂ) (v : E) := g v * osc t travel v

def Away (t : ℝ) (H g : E → ℂ) :=
  ∀ v, 1/2 ≤ ‖v‖ → ‖v‖ ≤ 5 → H v = wave t g v

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem packet_point (hs : Active a) (hn : Narrow ρ) (hH : Away t H g)
    (x z ξ y : E) (hz : ‖z‖ ≤ 1) :
    amplitude ρ a g x z ξ y * osc t (phase x z ξ) y =
      ((ρ (y-x):ℂ) * ((a (mid x y,ξ):ℂ) * plane t (y-x) ξ)) * H (y-z) := by
  by_cases h : ρ (y-x) = 0
  · simp [amplitude,h]
  by_cases h' : a (mid x y,ξ) = 0
  · simp [amplitude,h']
  have hm : Zone (mid x y) ξ := hs _ h'
  have hd : ‖x-y‖ ≤ 1/32 := (norm_sub_rev _ _).le.trans (hn _ h)
  obtain ⟨_,_,hu,hv⟩ := separated hm hd hz
  rw [hH _ hu hv]
  have hi : inner ℝ (x-y) ξ = -inner ℝ (y-x) ξ := by rw [← inner_neg_left,neg_sub]
  simp only [amplitude,Complex.real_smul,phase,wave,osc,plane,hi,Complex.ofReal_add,
    add_mul,Complex.exp_add]
  ring

theorem packet_integrable (hs : Active a) (hn : Narrow ρ)
    (ha : Continuous a) (hρ : Continuous ρ) (hg : Continuous g)
    (t : ℝ) (x z : E) (hz : ‖z‖ ≤ 1) :
    Integrable (fun p : E × E => amplitude ρ a g x z p.1 p.2 *
      osc t (phase x z p.1) p.2) (volume.prod volume) := by
  let := FiniteDimensional.proper ℝ E
  have hc : Continuous (fun p : E × E => amplitude ρ a g x z p.1 p.2 *
      osc t (phase x z p.1) p.2) := by
    have hv : Continuous (travel (E:=E)) := travel_smooth.continuous
    unfold amplitude mid osc phase
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E × E) 4)
  intro p hp
  have hy : amplitude ρ a g x z p.1 p.2 ≠ 0 := fun he => hp (mul_eq_zero_of_left he _)
  obtain ⟨hm,hd⟩ := active_support hs hn hy
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨by linarith [hm.2.2.2],(separated hm hd hz).2.1⟩

def combined (t : ℝ) (a : Slice E) (H : E → ℂ) (x z : E) :=
  (t^4:ℝ)⁻¹ • ∫ y, atom t a x y * H (y-z)

theorem packet_eq {K : Mask E} (hk : Realizes volume (density χ) K)
    (hr : 2*Real.pi*χ.rOut ≤ 1/32) (ht : 0 < t) (hs : Active a) (ha : Continuous a)
    (hg : Continuous g) (hH : Away t H g) (x z : E) (hz : ‖z‖ ≤ 1) :
    combined t (K t a) H x z = packet (shield χ) t a g x z := by
  have hn : Narrow (shield χ) := shield_radius χ hr
  have h := packet_integrable hs hn ha (shield_cont χ).continuous hg t x z hz
  unfold combined packet emitted
  rw [integral_integral_swap h]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [hs.masked_atom ha ht hk,atom,← integral_const_mul,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ (fun ξ => (packet_point hs hn hH x z ξ y hz).symm))

#print axioms packet_point
#print axioms packet_integrable
#print axioms packet_eq
end Emission
end Helmholtz.Instability.P1Flow

