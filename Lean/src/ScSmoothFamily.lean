import ScMollifierUniform

/-!
Section 4, lines 772–787. Uniform quantifiers for both priors.
The first input is ordinary Sobolev embedding on ℝ² for a real
compact perturbation. The strict inequality α < 1/2 matters.
It is never specialised to the excluded endpoint.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration.Virial


def SobolevEmbedding : Prop :=
  ∀ a : ℝ, 0 < a → a < 1/2 →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ScalarField, Continuous n → ∀ M : ℝ,
      0 ≤ M → Sobolev52 n M → FirstBound n (1 + K*M) ∧ HolderGrad n (1 + K*M) a

variable {μ : Measure Plane} [IsProbabilityMeasure μ] {k : ScalarField}
variable {D M R α a : ℝ}

theorem first_enlarge {n : ScalarField} {D' : ℝ}
    (hn : FirstBound n D) (hd : D ≤ D') : FirstBound n D' :=
  ⟨hn.cd,fun x => (hn.bound x).trans hd,fun x => (hn.grad x).trans hd⟩

theorem holder_enlarge {n : ScalarField} {D' : ℝ}
    (hn : HolderGrad n D α) (hd : D ≤ D') : HolderGrad n D' α :=
  fun x y => (hn x y).trans (mul_le_mul_of_nonneg_right hd (by positivity))

theorem uniform_first (emb : SobolevEmbedding) (hα : 0 < α) (hu : α < 1/2)
    (hM : 0 ≤ M) (hD : 0 < D) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ n : ScalarField, Continuous n →
      Coefficient n D ∨ Sobolev52 n M →
      FirstBound n J ∧ HolderGrad n J α := by
  obtain ⟨K,hK,he⟩ := emb α hα hu
  have hs : 0 ≤ K*M := mul_nonneg (by linarith) hM
  refine ⟨2*D+1+K*M,by linarith,?_⟩
  intro n hc hn
  rcases hn with h | h
  · exact ⟨first_enlarge (coefficient_first h) (by linarith),
      holder_enlarge (coefficient_holder h hα.le (by linarith)) (by linarith)⟩
  · obtain ⟨hf,hg⟩ := he _ hc _ hM h
    exact ⟨first_enlarge hf (by linarith),holder_enlarge hg (by linarith)⟩

def radius (h : ℝ) := h ^ (39/40:ℝ)

theorem radius_small {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H → 0 < radius h ∧ radius h ≤ ε := by
  refine ⟨ε ^ (40/39:ℝ),by positivity,?_⟩
  intro h hh hs
  unfold radius
  refine ⟨by positivity,(Real.rpow_le_rpow hh.le hs.le (by norm_num : (0:ℝ) ≤ 39/40)).trans_eq ?_⟩
  rw [← Real.rpow_mul he.le,show (40/39:ℝ)*(39/40) = 1 by norm_num,Real.rpow_one]

/-- Simultaneous estimates. Every constant, including the complete
table of higher derivative costs, is chosen before n and h. -/
theorem smooth_family (api : TestConvolution) (emb : SobolevEmbedding) (hf : ForwardCompact)
    (hk : BaseKernel μ k) (hα : 0 < α) (hu : α < 1/2)
    (hM : 0 ≤ M) (hD : 0 < D) (ha : 0 < a) :
    ∃ J H : ℝ, ∃ L : Plane → List Plane → ℝ,
      1 ≤ J ∧ 0 < H ∧
      ∀ n : ScalarField, DiskData n D R → (∀ x, a ≤ n x) →
        Coefficient n D ∨ Sobolev52 n M →
      ∀ h : ℝ, 0 < h → h < H →
        let m := mollify μ (radius h) n
        ContDiff ℝ ∞ m ∧ FirstBound m (2*J) ∧ HolderGrad m (2*J) α ∧
        (∀ x, a/2 ≤ m x) ∧ (∀ x, R + radius h < ‖x‖ → m x = 1) ∧
        (∀ x, |m x - n x| ≤ 2*(J * radius h)) ∧
        (∀ x, ‖fderiv ℝ m x - fderiv ℝ n x‖ ≤ 2*(J * radius h^α)) ∧
        (∀ v vs x, |along (step m v) vs x| ≤
          L v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) ∧
        ((∀ x, |m x - n x| ≤ max D (3*M) * (radius h)^2) ∨
          ∃ q : Signal, (∀ᵐ x ∂(volume : Measure Plane), q x = ((m x - n x : ℝ) : ℂ)) ∧
            ‖q‖ ≤ max D (3*M) * (radius h)^(5/2:ℝ)) := by
  obtain ⟨J,hJ,hs⟩ := uniform_first emb hα hu hM hD
  have hp : 0 < J := by linarith
  obtain ⟨H,hH,hr⟩ := radius_small (ε := a/(4*J)) (by positivity)
  refine ⟨J,H,derivativeCost k J,hJ,hH,?_⟩
  intro n hn hl hn' h hh ht
  obtain ⟨hb,hg⟩ := hs n hn.cont hn'
  obtain ⟨hrp,hrs⟩ := hr h hh ht
  have hsmall : 4*J*radius h ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*J)).mp hrs
  exact ⟨mollify_smooth api hk hb hrp,mollify_first_bound api hk hb hrp,
    mollify_holder api hk hb hg hrp,mollify_positive hk hb ha hl hrp hsmall,
    fun _ hx => mollify_exterior hk.unit hrp.le hn.exterior hx,
    value_near hk hb hrp,gradient_near api hk hb hg hα.le hrp,
    mollify_higher_scale api hk hb hh,mollify_prior hf hk.unit hn hn' hrp.le⟩

#print axioms first_enlarge
#print axioms holder_enlarge
#print axioms uniform_first
#print axioms radius_small
#print axioms smooth_family

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
