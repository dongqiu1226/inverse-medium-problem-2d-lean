import Helmholtz.P1S6EmissionAmplitude
import Helmholtz.P1S6EmissionAtom

/-! Lemma 6.3, lines 2513–2555. Class C. From incoming support to the actual truncated scalar kernel. Compact momentum gives an absolutely convergent integral, and reality of the symbol gives symmetry. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

open MeasureTheory Complex Cutoff
open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : E × E → ℝ} {χ : ContDiffBump (0:E)} {t : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem Active.compact (hs : Active a) : HasCompactSupport a := by
  let := FiniteDimensional.proper ℝ E
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E × E) 3)
  intro p hp
  have h := hs p hp
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨h.2.1,by linarith [h.2.2.2]⟩

theorem Active.integrable (hs : Active a) (ha : Continuous a) (m : E) :
    Integrable (fun ξ => a (m,ξ)) := by
  let := FiniteDimensional.proper ℝ E
  apply (ha.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 2)
  exact fun ξ hξ => by simpa [Metric.mem_closedBall] using (hs (m,ξ) hξ).2.2.2

theorem Active.atom_cont (hs : Active a) (ha : Continuous a) (t : ℝ) :
    Continuous (Function.uncurry (atom t a)) := by
  let := FiniteDimensional.proper ℝ E
  let f (p : E × E) (ξ : E) := (a (mid p.1 p.2,ξ):ℂ) * plane t (p.2-p.1) ξ
  have hc : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry mid plane osc
    fun_prop
  have he (p : E × E) : (∫ ξ in Metric.closedBall (0:E) 2, f p ξ) = atom t a p.1 p.2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro ξ hξ
    have hz : a (mid p.1 p.2,ξ) = 0 := by
      by_contra h
      exact hξ (by simpa [Metric.mem_closedBall] using (hs _ h).2.2.2)
    simp [f,hz]
  have h := continuous_parametric_integral_of_continuous (μ:=volume) hc (isCompact_closedBall (0:E) 2)
  simp_rw [he] at h
  exact h

theorem Active.masked_atom (hs : Active a) (ha : Continuous a) (ht : 0 < t) {K : Mask E}
    (hk : Realizes volume (density χ) K) (x y : E) :
    atom t (K t a) x y = (shield χ (y-x):ℂ) * atom t a x y := by
  obtain ⟨x₀,h⟩ := ha.norm.exists_forall_ge_of_hasCompactSupport hs.compact.norm
  exact atom_cut χ hk ha ⟨‖a x₀‖,h⟩ ht x y (hs.integrable ha _)

theorem atom_symmetry (a : Slice E) (t : ℝ) (x y : E) :
    conj (atom t a y x) = atom t a x y := by
  rw [atom,atom,← integral_conj]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [map_mul,Complex.conj_ofReal,mid,add_comm y x,plane,osc,
    ← Complex.exp_conj]
  rw [← neg_sub x y,inner_neg_left]
  simp [neg_div]

#print axioms Active.compact
#print axioms Active.integrable
#print axioms Active.atom_cont
#print axioms Active.masked_atom
#print axioms atom_symmetry
end Emission
end Helmholtz.Instability.P1Flow

