import WFC3Weight
import Helmholtz.Instability

/-! Summation on the physical Fourier transform. The bound is an actual
H^(5/2) estimate for the physical average, with explicit L² representative. -/
noncomputable section
open MeasureTheory Helmholtz.Data Filter
open scoped FourierTransform Real Topology
namespace Helmholtz.Instability.Strip

def h52rep (f : Plane → ℂ) (u : HSpace) : Prop := ⇑u =ᵐ[volume] weighted f

theorem weighted_add {f g : Plane → ℂ} (hf : Integrable f) (hg : Integrable g) :
    weighted (f+g) = weighted f + weighted g := by
  have he : 𝓕 (f+g) = 𝓕 f + 𝓕 g :=
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf hg
  funext ξ
  simp only [weighted,he,Pi.add_apply,smul_add]

theorem weighted_smul (f : Plane → ℂ) (r : ℝ) :
    weighted (r • f) = r • weighted f := by
  have he : 𝓕 (r • f) = r • 𝓕 f := by
    funext ξ
    rw [Pi.smul_apply,Real.fourier_eq',Real.fourier_eq',← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [Pi.smul_apply,smul_comm]
  funext ξ
  simp only [weighted,he,Pi.smul_apply]
  exact smul_comm _ _ _

theorem h52rep_smul {f : Plane → ℂ} {u : HSpace} (h : h52rep f u) (r : ℝ) :
    h52rep (r • f) (r • u) := by
  rw [h52rep,weighted_smul]
  filter_upwards [Lp.coeFn_smul r u,h] with ξ hξ h'
  rw [hξ,Pi.smul_apply,Pi.smul_apply,h']

theorem h52rep_sum {f : ℕ → Plane → ℂ} {u : ℕ → HSpace}
    (hi : ∀ j, Integrable (f j)) (h : ∀ j, h52rep (f j) (u j)) (P : ℕ) :
    h52rep (∑ j ∈ Finset.range P, f j) (∑ j ∈ Finset.range P, u j) := by
  induction P with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with ξ hξ
    rw [hξ,weighted,Real.fourier_eq']
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,h52rep,
      weighted_add (integrable_finsetSum' _ (fun _ _ => hi _)) (hi n)]
    filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range n, u j) (u n),ih,h n] with ξ hξ h₁ h₂
    rw [hξ,Pi.add_apply,Pi.add_apply,h₁,h₂]

theorem h52_average {f : ℕ → Plane → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ j, Integrable (f j)) (hm : ∀ j, MemLp (weighted (f j)) 2 volume)
    (gram : ∀ i j : ℕ, i ≤ j →
      |inner ℝ ((hm i).toLp _) ((hm j).toLp _)| ≤ C * (1/8 : ℝ) ^ (j-i))
    (P : ℕ) (hp : 0 < P) :
    ∃ u : HSpace, h52rep ((P : ℝ)⁻¹ • (∑ j ∈ Finset.range P, f j)) u ∧
      ‖u‖^2 ≤ (9/7)*C/P := by
  let z (j : ℕ) : HSpace := (hm j).toLp _
  have hz : ∀ j, h52rep (f j) (z j) := fun j => (hm j).coeFn_toLp
  exact ⟨_, h52rep_smul (h52rep_sum hi hz P) _,
    dyadic_average z hC P hp (fun i j ij _ => gram i j ij)⟩

#print axioms weighted_add
#print axioms weighted_smul
#print axioms h52rep_smul
#print axioms h52rep_sum
#print axioms h52_average
end Helmholtz.Instability.Strip
end
