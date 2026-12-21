import Helmholtz.P1S4UniformAction
import Helmholtz.P1S4SymbolClosure

/-! Lemma 4.2, C. Every compact momentum cutoff allowed by
the original interface is uniformly bounded on physical L².
Complex amplitudes are split into their real coordinates. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Rows Helmholtz.P1S4Actual
open Helmholtz.P1Fourier Helmholtz.P1S4Mode Helmholtz.P1Short
open scoped Real ContDiff
namespace Helmholtz.P1S4Test

theorem vertical {b : Pair → ℂ} {D : ℝ} (n : ℕ) (hb : ContDiff ℝ ∞ b)
    (hd : ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j b p‖ ≤ D) (x ξ : Plane) :
    ‖iteratedFDeriv ℝ n (fun z => b (x,z)) ξ‖ ≤ (n.factorial:ℝ)*D := by
  let L := ContinuousLinearMap.inr ℝ Plane Plane
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖((0:Plane),v)‖ ≤ _
    simp [Prod.norm_def]
  have h₁ (y : Plane) : HasFDerivAt (fun z => (x,z)) L y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id (𝕜:=ℝ) y)
  have h₂ : ContDiff ℝ ∞ (fun z : Plane => (x,z)) := by fun_prop
  have h := norm_iteratedFDeriv_comp_le hb h₂ (n:=n)
    (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)) ξ
    (fun i hi => hd _ hi _) (fun j hj _ => affine_budget h₁ hl ξ j hj)
  simpa only [one_pow,mul_one,Function.comp_def] using h

variable {a : Pair → ℂ} {D R h : ℝ}

theorem component (L : ℂ →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (hr : ∀ z, R < ‖z‖ → a z = 0) :
    Limited R (L ∘ a) :=
  ⟨L.contDiff.comp ha,fun z hz => by rw [Function.comp_apply,hr _ hz,map_zero]⟩

def componentCost (L : ℂ →L[ℝ] ℝ) (D R : ℝ) :=
  volume.real (closedBall (0:Plane) R) *
    (‖Complex.ofRealCLM.comp L‖ * ((Nat.factorial 3:ℝ)*D)) + 1

theorem component_jets (L : ℂ →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (hr : ∀ z, R < ‖z‖ → a z = 0) (hd : 0 < D)
    (hb : ∀ j ≤ 3, ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ D) :
    Jets (L ∘ a) (componentCost L D R) := by
  intro x j hj
  let s := (component L ha hr).pure.exchange.sectionAt x
  have hs : tsupport (s : Plane → ℂ) ⊆ closedBall (0:Plane) R := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    change ((L (a (x,z))):ℂ) ≠ 0 at hz
    by_contra he
    have hz' : R < ‖z‖ := by simpa [mem_closedBall] using he
    exact hz (by rw [hr _ (hz'.trans_le (norm_snd_le (x,z))),map_zero,Complex.ofReal_zero])
  unfold componentCost
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  apply compact_budget (isCompact_closedBall _ _) s hs
  intro y _
  have ht : ContDiff ℝ ∞ (fun z : Plane => a (x,z)) := ha.comp (contDiff_const.prodMk contDiff_id)
  have hv := (Complex.ofRealCLM.comp L).norm_iteratedFDeriv_comp_left
    (ht.contDiffAt (x:=y)) (n:=j) (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))
  exact hv.trans (mul_le_mul_of_nonneg_left
    ((vertical j ha (fun i hi => hb i (hi.trans hj)) x y).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hd.le)) (norm_nonneg _))

def realizesAt (h : ℝ) (a : Pair → ℂ) (B : Op) : Prop :=
  ∀ f : State, ∀ᵐ x ∂volume, B f x =
    ∫ ξ, mode x ξ * a (x,(2*π*h) • ξ) * (𝓕 f : State) ξ

theorem split_complex {B : Op} (hh : 0 < h) (ha : ContDiff ℝ ∞ a)
    (hr : ∀ z, R < ‖z‖ → a z = 0) (hb : realizesAt h a B) :
    B = action h (Complex.reCLM ∘ a) + Complex.I • action h (Complex.imCLM ∘ a) := by
  let u := Complex.reCLM ∘ a
  let v := Complex.imCLM ∘ a
  ext f : 1
  apply Lp.ext
  filter_upwards [hb f,(component Complex.reCLM ha hr).eval hh f,
    (component Complex.imCLM ha hr).eval hh f,
    Lp.coeFn_add (action h u f) (Complex.I • action h v f),
    Lp.coeFn_smul Complex.I (action h v f)] with x hx hu hv hf hg
  change B f x = (action h u f + Complex.I • action h v f) x
  rw [hx,hf,Pi.add_apply,hg,Pi.smul_apply,hu.2,hv.2,smul_eq_mul,← integral_const_mul,
    ← integral_add hu.1 (hv.1.const_mul _)]
  apply integral_congr_ae
  filter_upwards with ξ
  let z := a (x,(2*π*h) • ξ)
  change mode x ξ * z * (𝓕 f : State) ξ =
    mode x ξ * (z.re:ℂ) * (𝓕 f : State) ξ + Complex.I * (mode x ξ * (z.im:ℂ) * (𝓕 f : State) ξ)
  conv_lhs => rw [← Complex.re_add_im z]
  ring

#print axioms vertical
#print axioms component
#print axioms component_jets
#print axioms split_complex
end Helmholtz.P1S4Test
end

/-! Lemma 4.2, C. Uniform boundedness for both branches
of the original cutoff interface, with varying h. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Rows Helmholtz.P1S4Actual
open Helmholtz.P1Fourier Helmholtz.P1S4Mode Helmholtz.P1Short Helmholtz.P1S4Embed
open scoped Real ContDiff
namespace Helmholtz.P1S4Test

theorem component_uniform {a : Pair → ℂ} {D R h : ℝ} (hh : 0 < h) (L : ℂ →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (hr : ∀ z, R < ‖z‖ → a z = 0) (hd : 0 < D)
    (hb : ∀ j ≤ 3, ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ D) :
    ‖action h (L ∘ a)‖ ≤ Cost (componentCost L D R) :=
  action_bound (component L ha hr) hh (by unfold componentCost; positivity)
    (component_jets L ha hr hd hb)

theorem cutoff_uniform {b : Interfaces.Kernel} {B : ℝ → Op} (hb : Cutoff b B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ‖B h‖ ≤ C := by
  obtain ⟨K,hK,h₀⟩ := hb.1
  obtain ⟨D,hD,h₁⟩ := finite_budget hb 3
  rcases hb.2.2 with ⟨⟨S,hS,h₂⟩,h₃⟩|hs
  · obtain ⟨R,hR⟩ := (hK.prod hS).exists_bound_of_continuousOn continuous_id.continuousOn
    let A := Cost (componentCost Complex.reCLM D R) + Cost (componentCost Complex.imCLM D R)
    refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    filter_upwards [h₀,h₁,h₂,h₃,self_mem_nhdsWithin] with h ha hd hk ht hh
    have hr (z : Pair) (hz : R < ‖z‖) : b h z = 0 := by
      by_contra he
      have hu := subset_tsupport (b h) he
      exact hz.not_ge (hR z ⟨ha.2 _ hu,hk _ hu⟩)
    have hv : realizesAt h (b h) (B h) := fun f => (ht f).mono fun _ hf => hf.2
    have hp : 0 < h := hh
    rw [split_complex hp ha.1 hr hv]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,Complex.norm_I,one_mul]
    exact (add_le_add (component_uniform hp _ ha.1 hr hD hd)
      (component_uniform hp _ ha.1 hr hD hd)).trans (le_max_right _ A)
  refine ⟨D,hD,?_⟩
  filter_upwards [h₁,hs] with h hd ht
  apply opNorm_le_bound _ hD.le
  intro f
  have hu : ‖B h f‖ ≤ ‖D • f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ht.2 f,Lp.coeFn_smul D f] with x hx hy
    rw [hx,hy,Pi.smul_apply,norm_mul,norm_smul,Real.norm_of_nonneg hD.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [norm_iteratedFDeriv_zero] using hd 0 (by norm_num) (x,0)) (norm_nonneg _)
  rwa [norm_smul,Real.norm_of_nonneg hD.le] at hu

#print axioms component_uniform
#print axioms cutoff_uniform
end Helmholtz.P1S4Test
end
