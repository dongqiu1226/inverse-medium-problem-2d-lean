import OpticalMatching

/-!
Lemma 5.1. Angular data in the normalized exponential basis for dθ.
The outgoing coefficient uses -m, the incoming coefficient uses +n.
All internal fields may be L² classes. This module proves the Fourier
projection formula from the angular series with absolute majorants.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift

abbrev angles := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (2*π))
def periodR : ℝ := 2*π
def periodC : ℂ := (periodR:ℂ)

def character (n : ℤ) (t : ℝ) := wave ((n:ℝ)*t)

theorem period_pos : 0 < periodR := by unfold periodR; positivity
theorem period_ne : periodC ≠ 0 := by unfold periodC; exact_mod_cast period_pos.ne'

theorem character_norm (n : ℤ) (t : ℝ) : ‖character n t‖ = 1 := wave_norm _

theorem character_zero (t : ℝ) : character 0 t = 1 := by simp [character,wave]

theorem character_add (m n : ℤ) (t : ℝ) :
    character (m+n) t = character m t * character n t := by
  simp only [character,Int.cast_add,add_mul]
  exact PhaseLift.wave_add _ _

theorem character_end (n : ℤ) : character n (2*π) = 1 := by
  unfold character wave
  rw [show (((n:ℝ)*(2*π):ℝ):ℂ)*Complex.I = (n:ℂ)*(2*π*Complex.I) by
    push_cast; ring,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

theorem character_cont (n : ℤ) : Continuous (character n) := by
  unfold character wave
  fun_prop

theorem character_integral (n : ℤ) :
    (∫ t, character n t ∂angles) = if n = 0 then periodC else 0 := by
  have hp : 0 ≤ (2:ℝ)*π := period_pos.le
  unfold angles
  rw [← intervalIntegral.integral_of_le hp]
  by_cases hn : n = 0
  · subst n
    simp [character_zero,periodC,periodR,Complex.real_smul]
  rw [if_neg hn]
  let c := OpticalWKB.freq (n:ℝ)
  have hc : c ≠ 0 := by
    have hx : ((n:ℝ):ℂ) ≠ 0 := by exact_mod_cast hn
    exact mul_ne_zero Complex.I_ne_zero hx
  have h : (∫ t in (0:ℝ)..2*π, character n t * c) =
      character n (2*π) - character n 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp
      (character_cont n).continuousOn
    · intro t _
      exact OpticalWKB.carrier_deriv (n:ℝ) t
    · exact ((character_cont n).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const,character_end,
    show character n 0 = 1 by simp [character,wave],sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right hc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def moment (f : ℝ → E) (m : ℤ) := ∫ t, character m t • f t ∂angles

def sectionMode (a : ℤ → E) (n : ℤ) (t : ℝ) := character (-n) t • a n

theorem term_projection (a : ℤ → E) (m n : ℤ) :
    moment (sectionMode a n) m = if n = m then periodC • a m else 0 := by
  have he : (fun t => character m t • sectionMode a n t) =
      fun t => character (m + -n) t • a n := by
    funext t
    rw [sectionMode,smul_smul,character_add]
  rw [moment,he,integral_smul_const,character_integral]
  by_cases h : n = m
  · subst n
    simp
  · have h' : m + -n ≠ 0 := by omega
    simp [h,h']

def partialField (a : ℤ → E) (I : Finset ℤ) (t : ℝ) := ∑ n ∈ I, sectionMode a n t

theorem term_mem (a : ℤ → E) (m n : ℤ) :
    Integrable (fun t => character m t • sectionMode a n t) angles := by
  have h : Continuous (fun t => character m t • sectionMode a n t) :=
    (character_cont m).smul ((character_cont (-n)).smul continuous_const)
  exact (h.continuousOn.integrableOn_compact
    (show IsCompact (Icc (0:ℝ) (2*π)) from isCompact_Icc)).mono_set Ioc_subset_Icc_self

theorem block_projection (a : ℤ → E) (m : ℤ) (I : Finset ℤ) (h : m ∈ I) :
    moment (partialField a I) m = periodC • a m := by
  unfold moment partialField
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ (fun n _ => term_mem a m n)]
  change (∑ n ∈ I, moment (sectionMode a n) m) = _
  simp [term_projection,h]

theorem series_projection (a : ℤ → E) (f : ℝ → E)
    (hs : Summable (fun n => ‖a n‖))
    (hf : ∀ t : ℝ, HasSum (fun n => sectionMode a n t) (f t)) (m : ℤ) :
    moment f m = periodC • a m := by
  let S := ∑' n : ℤ, ‖a n‖
  have hI : Integrable (fun _ : ℝ => S) angles :=
    (continuousOn_const.integrableOn_compact
      (show IsCompact (Icc (0:ℝ) (2*π)) from isCompact_Icc)).mono_set Ioc_subset_Icc_self
  have ht : Tendsto (fun I : Finset ℤ => moment (partialField a I) m)
      atTop (𝓝 (moment f m)) := by
    unfold moment
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => S) ?_ ?_ hI ?_
    · filter_upwards with I
      have hc : Continuous (partialField a I) :=
        continuous_finsetSum _ fun n _ => (character_cont (-n)).smul continuous_const
      exact ((character_cont m).smul hc).aestronglyMeasurable
    · filter_upwards with I
      filter_upwards with t
      rw [norm_smul,character_norm,one_mul,partialField]
      refine (norm_sum_le _ _).trans ?_
      simp only [sectionMode,norm_smul,character_norm,one_mul]
      exact hs.sum_le_tsum I (fun _ _ => norm_nonneg _)
    · filter_upwards with t
      exact tendsto_const_nhds.smul (hf t)
  have he : ∀ᶠ I : Finset ℤ in atTop, moment (partialField a I) m = periodC • a m := by
    filter_upwards [eventually_ge_atTop ({m} : Finset ℤ)] with I hI'
    exact block_projection a m I (hI' (Finset.mem_singleton_self m))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

#print axioms period_pos
#print axioms period_ne
#print axioms character_norm
#print axioms character_zero
#print axioms character_add
#print axioms character_end
#print axioms character_cont
#print axioms character_integral
#print axioms term_projection
#print axioms term_mem
#print axioms block_projection
#print axioms series_projection
end Helmholtz.Simple.CircularData
end
