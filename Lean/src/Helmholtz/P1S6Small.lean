import Helmholtz.P1S6MaskRapid

/-! Lemma 6.3, lines 2513–2555. Class C. Eventual rates along an arbitrary positive semiclassical sequence. The constants may depend on the sequence. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Filter
open scoped Topology

def Small (t : ℕ → ℝ) (r : ℕ) (f : ℕ → F) :=
  ∃ C : ℝ, ∀ᶠ i in atTop, ‖f i‖ ≤ C*t i^r

variable {r : ℕ} {t : ℕ → ℝ} {f g : ℕ → F}

omit [NormedSpace ℝ F] in
theorem Small.add (hf : Small t r f) (hg : Small t r g) :
    Small t r (fun i => f i + g i) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hi hj)

omit [NormedSpace ℝ F] in
theorem Small.sub (hf : Small t r f) (hg : Small t r g) :
    Small t r (fun i => f i - g i) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hi hj)

omit [NormedSpace ℝ F] in
theorem Small.sum {ι : Type} (s : Finset ι) (f : ι → ℕ → F)
    (h : ∀ j, Small t r (f j)) :
    Small t r (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Eventually.of_forall (fun i => by simp)⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

omit [NormedSpace ℝ F] in
theorem Small.shift [NormedSpace ℂ F] (hf : Small t r f)
    (ht : ∀ i, 0 < t i) (hu : Tendsto t atTop (𝓝 0)) (z : ℂ) (j : ℕ) :
    Small t r (fun i => ((t i:ℂ)*z)^j • f i) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨‖z‖^j*C,?_⟩
  filter_upwards [hC,hu.eventually (gt_mem_nhds zero_lt_one)] with i hi hj
  rw [norm_smul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg (ht i).le,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (ht i).le (norm_nonneg z))
    (mul_le_of_le_one_left (norm_nonneg _) (le_of_lt hj)) j) hi (norm_nonneg _) (by positivity)

theorem small_unscale (ht : ∀ i, 0 < t i)
    (h : ∃ C : ℝ, ∀ᶠ i in atTop, ‖(t i^r)⁻¹ • f i‖ ≤ C) : Small t r f := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC] with i hi
  have hp := pow_pos (ht i) r
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_comm] at hi
  exact hi

namespace Cutoff
def Rapid (K : Mask E) :=
  ∀ (w : E × E → ℝ), Good w →
  ∀ (t : ℕ → ℝ), (∀ i, 0 < t i) → Tendsto t atTop (𝓝 0) →
  ∀ (a : ℕ → Slice E), SymbolSequence w a → ∀ r : ℕ,
    SymbolSequence w (fun i => (t i^r)⁻¹ • (a i - K (t i) (a i)))

open MeasureTheory
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    [SFinite μ] [Measure.IsAddRightInvariant μ]

theorem rapid_of_nested {φ ψ : E → ℝ} {K : Mask E} (hφ : Density μ φ)
    (hψ : Density μ ψ) (hs : Nested μ φ ψ) (hk : Realizes μ φ K) : Rapid K := by
  intro w hw t ht hu a ha r
  obtain ⟨T,ht'⟩ := P1Uniform.bounded_of_eventually (f:=t) (C:=1)
    ((hu.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hj => le_of_lt hj))
  exact mask_rapid hφ hψ hs hk ha hw ht ht' r

end Cutoff

#print axioms Small.add
#print axioms Small.sub
#print axioms Small.sum
#print axioms Small.shift
#print axioms small_unscale
#print axioms Cutoff.rapid_of_nested
end Helmholtz.Instability.P1Flow

