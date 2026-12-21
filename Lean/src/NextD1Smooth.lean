import NextD1Directions
import NextD1Motion
import HourAOriginal

/-! §4, lines 772–787. The scale h^ρ is not rounded. Each derivative
after the first costs exactly h^(-ρ), with losses chosen before h. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter Directions
open scoped Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.Paper.SmoothRows (smoothAt rho)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration.Virial (Coefficient)

variable {μ : Measure Plane} [IsProbabilityMeasure μ] {k : ScalarField}
  {S : Set Medium} {a D h : ℝ}

def derivativeTable (k : ScalarField) (D : ℝ) (n : ℕ) :=
  cost (derivativeCost k D (axis 0)) n + cost (derivativeCost k D (axis 1)) n

theorem full_derivatives (api : TestConvolution) (hk : BaseKernel μ k)
    {m : ScalarField} (hm : FirstBound m D) (hh : 0 < h) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ (n+1) (smoothAt μ m h) x‖ ≤
      derivativeTable k D n * h ^ (-(39/40:ℝ)*(n:ℝ)) := by
  have hs : ContDiff ℝ ∞ (smoothAt μ m h) :=
    mollify_smooth api hk hm (Real.rpow_pos_of_pos hh _)
  have he (v : Plane) :
      ‖iteratedFDeriv ℝ n (step (smoothAt μ m h) v) x‖ ≤
        cost (derivativeCost k D v) n * h ^ (-(39/40:ℝ)*(n:ℝ)) := by
    apply directional (step_smooth hs v) _ (by positivity)
    intro w hw
    simpa only [smoothAt,rho,hw] using mollify_higher_scale api hk hm hh v w x
  rw [derivativeTable,add_mul]
  exact axes hs (mul_nonneg (Directions.cost_pos _ _).le (by positivity))
    (mul_nonneg (Directions.cost_pos _ _).le (by positivity)) (he _) (he _)

def AllExponents (S : Set Medium) :=
  ∀ α : ℝ, 0 < α → α < 1/2 → ∃ J : ℝ, 1 ≤ J ∧
    ∀ u ∈ S, FirstBound u.n J ∧ HolderGrad u.n J α

theorem all_exponents (emb : SobolevEmbedding) (pr : Elliptic.PriorClass S) :
    AllExponents S := by
  obtain ⟨C,P,_,hp,h⟩ := pr
  intro α hα hu
  obtain ⟨J,hJ,hj⟩ := uniform_first emb hα hu hp (show 0 < P+1 by linarith)
  refine ⟨J,hJ,?_⟩
  intro u hmem
  apply hj _ u.cont
  rcases (h u hmem).2 with h₁|h₂
  · left
    exact ⟨by linarith, h₁.diff, h₁.pos,fun x => (h₁.upper x).trans (by linarith),
      fun x => (h₁.inv x).trans (by linarith),fun x => (h₁.grad x).trans (by linarith),
      fun x y => (h₁.lip x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
  · exact Or.inr h₂

theorem smoothing_path (api : TestConvolution) (hk : BaseKernel μ k)
    (ha : 0 < a) (hl : ∀ u ∈ S, ∀ x, a ≤ u.n x)
    (prior : AllExponents S) (σ : ℝ → S) : Smoothing (pathAt μ σ) := by
  obtain ⟨J,hJ,hb⟩ := prior (1/4) (by norm_num) (by norm_num)
  have hj : 0 < J := by linarith
  have hf (t : ℝ) := (hb _ (σ t).property).1
  refine ⟨?_,?_,?_⟩
  · obtain ⟨H,hH,hr⟩ := radius_small (ε := a/(4*J)) (by positivity)
    refine ⟨a/2,2*J,by positivity,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hH)] with t ht ht'
    obtain ⟨hrp,hrs⟩ := hr t ht ht'
    have hsmall : 4*J*radius t ≤ a := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 4*J)).mp hrs
    exact ⟨mollify_smooth api hk (hf t) hrp,fun x =>
      ⟨mollify_positive hk (hf t) ha (hl _ (σ t).property) hrp hsmall x,
       (le_abs_self _).trans ((mollify_first_bound api hk (hf t) hrp).bound x)⟩⟩
  · intro α hα hu
    obtain ⟨L,hL,hh⟩ := prior α hα hu
    refine ⟨2*L,by linarith,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mollify_holder api hk (hh _ (σ t).property).1 (hh _ (σ t).property).2
      (Real.rpow_pos_of_pos (show 0 < t from ht) _)
  · rintro (_|n) hn
    · omega
    refine ⟨derivativeTable k J n,add_pos (Directions.cost_pos _ _) (Directions.cost_pos _ _),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro x
    simpa only [Nat.cast_succ,add_sub_cancel_right,pathAt] using
      full_derivatives api hk (hf t) (show 0 < t from ht) n x

#print axioms smoothing_path
end Helmholtz.Nontrapping.ShellGain.Arc
end
