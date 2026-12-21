import HourFFlowTube

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Specify the spectral multiplier itself, rather than assuming
a sequence of finite spectral windows with the desired properties. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {«λ₀» : ℝ} {k : ℕ → ℝ} {C : Family E} {χ : ℝ → ℝ}

def SpectralAction (S : SphereChart E) (k : ℕ → ℝ) (χ : ℝ → ℝ) (C : Family E) :=
  ∀ n j : ℕ, ∀ v ∈ S.D j, C n v = (χ (((j:ℝ)+1/2)/k n):ℂ) • v

theorem SpectralAction.finite (hs : SpectralAction S k χ C)
    {b : ℝ} (hb : ∀ s, b ≤ s → χ s = 0) (hk : ∀ n, 1 ≤ k n) (n : ℕ) :
    FiniteWindow S (C n) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (b*k n)
  refine ⟨m,?_⟩
  intro j v hv
  rw [hs n j _ hv]
  refine ⟨(S.D j).smul_mem _ hv,?_⟩
  intro hj
  have hh : b ≤ ((j:ℝ)+1/2)/k n := by
    rw [le_div_iff₀ (zero_lt_one.trans_le (hk n))]
    linarith [show (m:ℝ) ≤ j by exact_mod_cast hj]
  rw [hb _ hh,Complex.ofReal_zero,zero_smul]

def spectralBump («hλ» : 0 < «λ₀») : ContDiffBump («λ₀»⁻¹) :=
  ⟨«λ₀»⁻¹/8,«λ₀»⁻¹/4,by positivity,by linarith [inv_pos.mpr «hλ»]⟩

theorem spectral_low («hλ» : 0 < «λ₀») :
    ∀ s : ℝ, s ≤ «λ₀»⁻¹/2 → spectralBump «hλ» s = 0 := by
  intro s hs
  apply (spectralBump «hλ»).zero_of_le_dist
  rw [Real.dist_eq]
  change «λ₀»⁻¹/4 ≤ _
  linarith [neg_le_abs (s-«λ₀»⁻¹),inv_pos.mpr «hλ»]

theorem spectral_high («hλ» : 0 < «λ₀») :
    ∀ s : ℝ, 2*«λ₀»⁻¹ ≤ s → spectralBump «hλ» s = 0 := by
  intro s hs
  apply (spectralBump «hλ»).zero_of_le_dist
  rw [Real.dist_eq]
  change «λ₀»⁻¹/4 ≤ _
  linarith [le_abs_self (s-«λ₀»⁻¹),inv_pos.mpr «hλ»]

theorem spectral_one («hλ» : 0 < «λ₀») : ∀ᶠ s in 𝓝 «λ₀»⁻¹, spectralBump «hλ» s = 1 := by
  filter_upwards [Metric.closedBall_mem_nhds _ (spectralBump «hλ»).rIn_pos] with s hs
  exact (spectralBump «hλ»).one_of_mem_closedBall hs

def Band (S : SphereChart E) («λ₀» : ℝ) (k : ℕ → ℝ) (C : Family E) : Prop :=
  ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∃ a : ℝ, 0 < a ∧ ∀ s ≤ a, χ s = 0) ∧ (∀ᶠ s in 𝓝 «λ₀»⁻¹, χ s = 1) ∧
    SpectralAction S k χ C

/-- Ordinary bounded spectral multiplier theorem on the sphere. -/
def MultiplierTheorem (S : SphereChart E) :=
  ∀ k : ℕ → ℝ, (∀ n, 1 ≤ k n) → ∀ χ : ℝ → ℝ,
    ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ s, |χ s| ≤ 1) →
    ∃ C : Family E, SpectralAction S k χ C ∧ ∀ n, ‖C n‖ ≤ 1

theorem make_band (hs : MultiplierTheorem S) («hλ» : 0 < «λ₀») (hk : ∀ n, 1 ≤ k n) :
    ∃ C : Family E, Band S «λ₀» k C ∧ Moderate (scale k) C ∧ ∀ n, FiniteWindow S (C n) := by
  let b := spectralBump «hλ»
  obtain ⟨C,hC,hb⟩ := hs k hk b b.contDiff b.hasCompactSupport
    (fun s => by rw [abs_of_nonneg b.nonneg];exact b.le_one)
  refine ⟨C,⟨b,b.contDiff,b.hasCompactSupport,
    ⟨«λ₀»⁻¹/2,by positivity,spectral_low «hλ»⟩,spectral_one «hλ»,hC⟩,?_,hC.finite (spectral_high «hλ») hk⟩
  exact ⟨0,1,zero_le_one,Eventually.of_forall fun n => by simpa using hb n⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
