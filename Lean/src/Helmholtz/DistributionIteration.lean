import Helmholtz.ScaleIteration

/-!
The weak support condition in Lemma 4.9, lines 1253–1271.
For the kernel of a bounded operator we use its action on elementary
test tensors. No pointwise representation of the kernel is required.
We localize twice, first in the input variable via the adjoint.
-/
noncomputable section
namespace Helmholtz.Nontrapping
open MeasureTheory Helmholtz2D.FiniteIteration
open scoped ContDiff

def realTest (φ : Plane → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : Signal :=
  let hp : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  let hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  (hp.toSchwartzMap hs).toLp 2 volume

theorem realTest_ae {φ : Plane → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∀ᵐ x : Plane ∂volume, realTest φ hd hc x = (φ x : ℂ) := by
  have hp : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  exact (hp.toSchwartzMap hs).coeFn_toLp 2 volume

/-- Real-valued probes suffice even for a complex signal. -/
theorem vanishes_on_open {U : Set Plane} (hU : IsOpen U) (z : Signal)
    (zero : ∀ (φ : Plane → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ U → inner ℂ (realTest φ hd hc) z = 0) :
    ∀ᵐ x : Plane ∂volume, x ∈ U → z x = 0 := by
  have hi : LocallyIntegrable (fun x => z x) volume :=
    (Lp.memLp z).locallyIntegrable (by norm_num)
  apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrableOn U)
  intro φ hd hc hφ
  refine Eq.trans ?_ (zero φ hd hc hφ)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realTest_ae hd hc] with x hx
  change φ x • z x = inner ℂ (realTest φ hd hc x) (z x)
  rw [hx, RCLike.inner_apply', Complex.conj_ofReal, Complex.real_smul]

/-- The pairing with φ(x)ψ(y) vanishes whenever its support misses the
allowed set in S × S. The first argument of inner is conjugate-linear. -/
def TensorSupport (S : Set Plane) (w : Plane → ℝ) (γ : ℝ)
    (T : Signal →L[ℂ] Signal) : Prop :=
  ∀ (φ ψ : Plane → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hd' : ContDiff ℝ ∞ ψ) (hc' : HasCompactSupport ψ),
    (∀ x ∈ tsupport φ, ∀ y ∈ tsupport ψ, x ∈ S → y ∈ S → w y < w x + γ) →
      inner ℂ (realTest φ hd hc) (T (realTest ψ hd' hc')) = 0

/-- Transfer from compactly supported input tests to any L² input
vanishing off U. -/
theorem transfer_open {U : Set Plane} (hU : IsOpen U)
    (T : Signal →L[ℂ] Signal) (g f : Signal)
    (hf : ∀ᵐ y : Plane ∂volume, y ∉ U → f y = 0)
    (test : ∀ (ψ : Plane → ℝ) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ),
      tsupport ψ ⊆ U → inner ℂ g (T (realTest ψ hd hc)) = 0) :
    inner ℂ g (T f) = 0 := by
  have null : ∀ᵐ y : Plane ∂volume, y ∈ U → (ContinuousLinearMap.adjoint T g) y = 0 := by
    apply vanishes_on_open hU
    intro ψ hd hc hs
    rw [ContinuousLinearMap.adjoint_inner_right, inner_eq_zero_symm]
    exact test ψ hd hc hs
  rw [← ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [null, hf] with y hy hf'
  change inner ℂ ((ContinuousLinearMap.adjoint T g) y) (f y) = 0
  by_cases h : y ∈ U
  · rw [hy h, inner_zero_left]
  · rw [hf' h, inner_zero_right]

/-- Strict slack in the support gain permits open sets on both sides.
No measure-zero hypothesis on a level surface of v is needed. -/
theorem tensor_shift {S : Set Plane} {w v : Plane → ℝ} {γ η : ℝ}
    {T : Signal →L[ℂ] Signal} (hs : TensorSupport S w γ T)
    (hv : Continuous v) (eq : Set.EqOn v w S) (slack : η < γ)
    (t : ℝ) (f : Signal) (hf : f ∈ level v t) :
    T f ∈ level v (t - η) := by
  let U := {y : Plane | v y < t + (γ - η)}
  let V := {x : Plane | t - η < v x}
  have hU : IsOpen U := isOpen_lt hv continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const hv
  change ∀ᵐ y : Plane ∂volume, t < v y → f y = 0 at hf
  have hin : ∀ᵐ y : Plane ∂volume, y ∉ U → f y = 0 := by
    filter_upwards [hf] with y hy
    intro h
    change ¬ v y < t + (γ - η) at h
    exact hy (by linarith only [slack, h])
  change ∀ᵐ x : Plane ∂volume, x ∈ V → T f x = 0
  apply vanishes_on_open hV (T f)
  intro φ hd hc hout
  apply transfer_open hU T _ f hin
  intro ψ hd' hc' hin'
  apply hs φ ψ hd hc hd' hc'
  intro x hx y hy hxS hyS
  have h₁ : t - η < v x := hout hx
  have h₂ : v y < t + (γ - η) := hin' hy
  rw [← eq hxS, ← eq hyS]
  linarith only [h₁,h₂]

/-- A bounded continuous extension with the same extrema. -/
theorem extend_weight {S : Set Plane} (hS : IsClosed S) {w : Plane → ℝ}
    (hw : ContinuousOn w S) {a b : ℝ} (hab : a ≤ b)
    (bounds : ∀ x ∈ S, a ≤ w x ∧ w x ≤ b) :
    ∃ v : Plane → ℝ, Continuous v ∧ Set.EqOn v w S ∧ ∀ x, a ≤ v x ∧ v x ≤ b := by
  let f : C(S, ℝ) := ⟨S.restrict w, continuousOn_iff_continuous_restrict.mp hw⟩
  have hf : ∀ x, f x ∈ Set.Icc a b := fun x => bounds x x.property
  obtain ⟨g, hg, he⟩ := f.exists_restrict_eq_forall_mem_of_closed hf
    ⟨a, le_rfl, hab⟩ hS
  refine ⟨g, g.continuous, ?_, hg⟩
  intro x hx
  exact DFunLike.congr_fun he (⟨x, hx⟩ : S)

/-- Lemma 4.9 for general bounded operators with the tensor support
property. T is signed, approximating -A in operator norm. -/
theorem distribution_iteration {q : ℕ} (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (A T : ℝ → Fin q → Signal →L[ℂ] Signal) (u g : ℝ → Signal)
    (S : Set Plane) (hS : IsClosed S) (w : Plane → ℝ) (hw : ContinuousOn w S)
    {a b γ B d : ℝ} {L : ℕ} (hB : 0 ≤ B) (hd : 0 < d) (hab : a ≤ b)
    (bounds : ∀ x ∈ S, a ≤ w x ∧ w x ≤ b)
    (kernels : ∀ k : ℝ, 0 < k → k < d → ∀ j, TensorSupport S w γ (T k j))
    (gap : b - a < (L : ℝ) * γ)
    (eqn : ∀ k : ℝ, 0 < k → k < d →
      u k = g k - ∑ j : Fin q, A k j (u (σ j * k)))
    (hA : ∀ k : ℝ, 0 < k → k < d → ∀ j, ‖A k j‖ ≤ B)
    (rapid : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧
      ∀ k : ℝ, 0 < k → k < r → ∀ j, ‖-A k j - T k j‖ ≤ C * k ^ M) :
    ScaleEstimate σ L u g := by
  obtain ⟨v, hv, heq, hbounds⟩ := extend_weight hS hw hab bounds
  have hl : (0 : ℝ) < L := by
    by_contra! h
    have : (L : ℝ) = 0 := le_antisymm h (by positivity)
    rw [this, zero_mul] at gap
    linarith
  obtain ⟨η,hη,hs⟩ := exists_between ((div_lt_iff₀ hl).mpr
    (show b - a < γ * L by rwa [mul_comm γ]))
  have hg : b - a < (L : ℝ)*η := by rw [mul_comm]; exact (div_lt_iff₀ hl).mp hη
  refine uniform_iteration σ hσ (fun k j => (-A k j).toLinearMap.toAddMonoidHom)
    (fun k j => (T k j).toLinearMap.toAddMonoidHom) u g (level v)
    hB hd (level_top fun x => (hbounds x).2) (level_bottom fun x => (hbounds x).1)
    (fun k hk hk' j => tensor_shift (kernels k hk hk' j) hv heq hs) hg ?_ ?_ ?_
  · intro k hk hk'
    change u k = g k + ∑ j : Fin q, -(A k j (u (σ j * k)))
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
    exact eqn k hk hk'
  · intro k hk hk' j x
    change ‖-(A k j x)‖ ≤ B * ‖x‖
    rw [norm_neg]
    exact ((A k j).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hA k hk hk' j) (norm_nonneg x))
  · intro M hM
    obtain ⟨C, hC, r, hr, err⟩ := rapid M hM
    refine ⟨C,hC,r,hr,?_⟩
    intro k hk hk' j x
    exact ((-A k j - T k j).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (err k hk hk' j) (norm_nonneg x))

#print axioms realTest_ae
#print axioms vanishes_on_open
#print axioms transfer_open
#print axioms tensor_shift
#print axioms extend_weight
#print axioms distribution_iteration

end Helmholtz.Nontrapping
end
