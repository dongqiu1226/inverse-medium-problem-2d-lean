import CnAngularMass
import InxSource

/-!
Lemma 2.3 and Lemma 3.2, equations (graf) and (jacobi).
Extract the signed Fourier coefficient on a full turn with the same positive
character as the free-source expansion. Integrate with dθ/(2π) only in the
normalised coefficient. The product L² norm in the comparison uses dθ.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


open Helmholtz.Simple.CircularData (character)
open Helmholtz.Simple.PhaseLift (wave)

def normalized (f : Slice) (j : ℤ) : ℂ := raw f j / ((2*π:ℝ):ℂ)

theorem character_phase (i : ℤ) (θ : ℝ) : character i θ = phase i θ := by
  unfold character Helmholtz.Simple.wave phase
  push_cast
  congr 1 <;> ring

theorem exp_negative (i : ℤ) (θ : ℝ) :
    conj (phase i θ) = phase (-i) θ := by
  have h := phase_cancel i 0 θ
  rw [zero_sub,show phase 0 θ = 1 by simp [phase],one_mul] at h
  exact h

theorem integral_mode (i j : ℤ) (a : ℂ) :
    (∫ θ, phase (-i) θ * a * conj (phase j θ) ∂ν) =
      if i = -j then ((2*π:ℝ):ℂ)*a else 0 := by
  have he (θ : ℝ) : phase (-i) θ * a * conj (phase j θ) = phase (-i-j) θ*a := by
    rw [← phase_cancel]
    ring
  simp_rw [he]
  rw [integral_mul_const]
  split_ifs with h
  · rw [show -i-j = 0 by omega,phase_integral_same]
  · rw [phase_integral_zero (show -i-j ≠ 0 by omega),zero_mul]

theorem finite_project {c : ℤ → ℂ} {s : Finset ℤ} {j : ℤ} (hj : -j ∈ s) :
    raw (fun θ ↦ ∑ i ∈ s, phase (-i) θ*c i) j = ((2*π:ℝ):ℂ)*c (-j) := by
  simp only [raw,Finset.sum_mul]
  rw [integral_finsetSum]
  · simp only [integral_mode,Finset.sum_ite_eq',if_pos hj]
  · intro i _
    exact raw_integrable ((phase_cont _).mul continuous_const) j

theorem infinite_project {c : ℤ → ℂ} {f : Slice}
    (h : ∀ θ, HasSum (fun i ↦ phase (-i) θ*c i) (f θ)) (j : ℤ) :
    normalized f j = c (-j) := by
  have hc : Summable (fun i ↦ ‖c i‖) := by
    simpa only [norm_mul,phase_norm,one_mul] using (h 0).summable.norm
  let S := fun (s : Finset ℤ) (θ : ℝ) ↦ ∑ i ∈ s, phase (-i) θ*c i
  have hs (s) : Continuous (S s) :=
    continuous_finsetSum _ fun i _ ↦ (phase_cont _).mul continuous_const
  have hb (s θ) : ‖S s θ*conj (phase j θ)‖ ≤ ∑' i, ‖c i‖ := by
    rw [raw_norm]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,phase_norm,one_mul]
    exact hc.sum_le_tsum s (fun _ _ ↦ norm_nonneg _)
  have he : Tendsto (fun s ↦ raw (S s) j) atTop (𝓝 (raw f j)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ∑' i, ‖c i‖)
      (Eventually.of_forall fun s ↦ (raw_integrable (hs s) j).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ Eventually.of_forall (hb s)) (compact_arc continuous_const)
      (Eventually.of_forall fun θ ↦ (show Tendsto (fun s ↦ S s θ) atTop (𝓝 (f θ))
        from h θ).mul_const _)
  have hi : (fun s ↦ raw (S s) j) =ᶠ[atTop] fun _ ↦ ((2*π:ℝ):ℂ)*c (-j) := by
    filter_upwards [eventually_ge_atTop ({-j} : Finset ℤ)] with s hs'
    exact finite_project (hs' (Finset.mem_singleton_self _))
  have ht := tendsto_nhds_unique (he.congr' hi) tendsto_const_nhds
  rw [normalized,ht,mul_comm,mul_div_cancel_right₀]
  exact_mod_cast (by positivity : (2*π:ℝ) ≠ 0)

#print axioms character_phase
#print axioms exp_negative
#print axioms integral_mode
#print axioms finite_project
#print axioms infinite_project

end Helmholtz.Direct.Comparison
end
