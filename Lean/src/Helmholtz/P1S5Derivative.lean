import Helmholtz.P1S5Translation
import Helmholtz.P1S5Fatou
import Helmholtz.P1S5Schur

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
A uniform L² estimate on first differences yields the Fourier derivative
bound at the same constant. Both coordinate directions are used below.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Interfaces Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Filter FourierTransform
open scoped Topology
set_option maxHeartbeats 1100000

theorem freq_norm (v : Contrast) : ‖freq v‖ = ‖v‖ := by
  rw [freq,Lp.norm_fourier_eq]
  have hs : ‖Complex.ofRealCLM.compLp v‖^2 = ‖v‖^2 := by
    rw [energy,real_energy]
    apply integral_congr_ae
    filter_upwards [Complex.ofRealCLM.coeFn_compLp v] with ξ hξ
    rw [hξ]
    simp
  nlinarith only [hs,norm_nonneg (Complex.ofRealCLM.compLp v),norm_nonneg v]

def Difference (f : Contrast) (B : ℝ) : Prop :=
  ∀ j : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ g : Contrast, Integrable (⇑g) volume ∧
    ‖g‖ ≤ B ∧ ∀ᵐ x ∂volume, g x = t⁻¹ * (f (x+t • direction j)-f x)

def partialWave (f : Contrast) (j : Fin 2) (ξ : Plane) :=
  factor j ξ * freq f ξ

theorem moment {f : Contrast} {B : ℝ} (hf : Integrable (⇑f) volume)
    (hd : Difference f B) (j : Fin 2) :
    Integrable (fun ξ => ‖partialWave f j ξ‖^2) ∧
      (∫ ξ, ‖partialWave f j ξ‖^2) ≤ B^2 := by
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht' (n : ℕ) : t n ≤ 1 := by
    unfold t
    exact div_le_self zero_le_one (by simp)
  have hl : Tendsto t atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (ht n).ne'⟩
  choose g hg hb he using fun n => hd j (t n) (ht n) (ht' n)
  have hm : Continuous (factor j) := by unfold factor; fun_prop
  refine fatou_l2 (g := fun n => freq (g n))
    (hm.measurable.mul (Lp.stronglyMeasurable (freq f)).measurable)
    (fun n => (freq_norm _).trans_le (hb n)) ?_
  filter_upwards [lift_fourier hf,ae_all_iff.mpr (fun n => lift_fourier (hg n))]
    with ξ hξ hx
  refine ((phase_limit j ξ).comp hl |>.mul_const (freq f ξ)).congr ?_
  intro n
  exact (congrArg (fun z => slope (phase j ξ) 0 (t n) * z) hξ).trans
    ((diff_fourier hf (he n) ξ).symm.trans (hx n).symm)

#print axioms freq_norm
#print axioms moment
end Helmholtz.P1S5Kernel
end
