import Helmholtz.P1S6EmissionGain
import Helmholtz.P1S6EmissionDivide

/-! Lemma 6.3, lines 2513–2555. Class C. Pointwise kernel estimates for the composed proper Weyl cutoff and a freely emitted wave. All constants are uniform over observation, source and momentum. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

open MeasureTheory ContinuousLinearMap

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {a : ℕ → E × E → ℝ} {g : ℕ → E → ℂ} {ρ : E → ℝ}
  {x z ξ : ℕ → E} {t : ℕ → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem midpoint_bound (ha : Uniform a) (x ξ : ℕ → E) :
    Uniform (fun i y => a i (mid (x i) y,ξ i)) := by
  let L : E →L[ℝ] E × E := (2:ℝ)⁻¹ • inl ℝ E E
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp only [L,_root_.smul_apply,inl_apply,one_mul,norm_smul,Prod.norm_def,norm_zero,
      max_eq_left (norm_nonneg _)]
    rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have hh := BoundedJets.pullback (translate ha (fun i => ((2:ℝ)⁻¹ • x i, ξ i))) L hl
  simpa only [Function.comp_def,L,_root_.smul_apply,inl_apply,Prod.smul_mk,
    Prod.mk_add_mk,smul_zero,zero_add,add_zero,mid,smul_add,add_comm] using hh

def amplitude (ρ : E → ℝ) (a : E × E → ℝ) (g : E → ℂ) (x z ξ y : E) :=
  ρ (y-x) • (a (mid x y,ξ) • g (y-z))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem amplitude_uniform (ha : Uniform a) (hg : Uniform g)
    (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ) (x z ξ : ℕ → E) :
    Uniform (fun i => amplitude ρ (a i) (g i) (x i) (z i) (ξ i)) := by
  have hr := translate (fixed hρ hk) (fun i => -x i)
  have ht := translate hg (fun i => -z i)
  simp only [← sub_eq_add_neg] at hr ht
  exact product hr (product (midpoint_bound ha x ξ) ht)

def Active (a : E × E → ℝ) := ∀ p, a p ≠ 0 → Zone p.1 p.2

def Narrow (ρ : E → ℝ) := ∀ u, ρ u ≠ 0 → ‖u‖ ≤ 1/32

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem active_support {a : E × E → ℝ} {g : E → ℂ} {x z ξ y : E}
    (hs : Active a) (hn : Narrow ρ) (h : amplitude ρ a g x z ξ y ≠ 0) :
    Zone (mid x y) ξ ∧ ‖x-y‖ ≤ 1/32 := by
  have hm : a (mid x y,ξ) ≠ 0 := fun he => h (by simp [amplitude,he])
  have ht : ρ (y-x) ≠ 0 := fun he => h (by simp [amplitude,he])
  exact ⟨hs _ hm,(norm_sub_rev _ _).le.trans (hn _ ht)⟩

def emitted (ρ : E → ℝ) (t : ℝ) (a : E × E → ℝ) (g : E → ℂ) (x z ξ : E) :=
  ∫ y, amplitude ρ a g x z ξ y * osc t (phase x z ξ) y

theorem emitted_seq (ha : Uniform a) (hs : ∀ i, Active (a i))
    (hg : Uniform g) (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ) (hn : Narrow ρ)
    (ht : ∀ i, 0 < t i) (hx : ∀ i, ‖x i‖ ≤ 4) (hz : ∀ i, ‖z i‖ ≤ 1)
    (ξ : ℕ → E) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      ‖emitted ρ (t i) (a i) (g i) (x i) (z i) (ξ i)‖ ≤ C*t i^r := by
  let := FiniteDimensional.proper ℝ E
  refine gains ht hx (φ:=fun i => phase (x i) (z i) (ξ i)) (fun _ => phase_smooth _ _ _)
    (joint_uniform x z ξ) (isCompact_closedBall (0:E) 4)
    (amplitude_uniform ha hg hρ hk x z ξ) ?_ ?_ r
  · intro i y hy
    obtain ⟨hm,he⟩ := active_support (hs i) hn hy
    simpa [Metric.mem_closedBall] using (separated hm he (hz i)).2.1
  intro i y hy
  obtain ⟨hm,he⟩ := active_support (hs i) hn hy
  exact joint_inverse hm he (hz i)

#print axioms midpoint_bound
#print axioms amplitude_uniform
#print axioms active_support
#print axioms emitted_seq
end Emission
end Helmholtz.Instability.P1Flow

