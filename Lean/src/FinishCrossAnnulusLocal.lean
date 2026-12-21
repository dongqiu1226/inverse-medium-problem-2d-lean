import FinishDLong
import Helmholtz.P1S4Interpolate

/-!
§4.8, main.tex 798, 1211–1220 (C).  Rapid decay in an open
ordered region is a statement about spatial derivatives.  We use
a smaller positive common gap.  The difference quotients below
only sample values inside the larger region.  No estimate on the
boundary of the region is used.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late.LongJets
open Set Filter Metric
open scoped ContDiff Topology
open Helmholtz.Interfaces (Pair)
open Helmholtz.Data (Plane)

theorem local_interpolation {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) {D A t : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ A)
    (ht : 0 < t) (hb : ∀ u v, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ D*‖u-v‖)
    (x : E) (h₀ : ∀ y, dist y x ≤ t → ‖f y‖ ≤ A) :
    ‖fderiv ℝ f x‖ ≤ D*t + 2*A/t := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + t • v
  have he : y-x = t • v := add_sub_cancel_left _ _
  have hy : dist y x = t := by
    rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg ht.le,hv,mul_one]
  have hh := P1S4Mean.difference hf hd hb x y
  rw [he,map_smul,norm_smul,Real.norm_of_nonneg ht.le,hv,mul_one] at hh
  have h₁ := norm_le_norm_sub_add (t • (fderiv ℝ f x v)) (f y-f x)
  rw [norm_sub_rev (t • _),norm_smul,Real.norm_of_nonneg ht.le] at h₁
  have h₂ := (norm_sub_le (f y) (f x)).trans
    (add_le_add (h₀ y hy.le) (h₀ x (by simpa using ht.le)))
  apply le_of_mul_le_mul_left _ ht
  exact h₁.trans ((add_le_add hh h₂).trans_eq (by field_simp <;> ring))

private theorem local_step {h C D : ℝ} (hh : 0 < h)
    (hc : 0 < C) (hd : 0 < D) (j N k : ℕ)
    {f : Pair → ℂ} (hf : ContDiff ℝ (j+2 : ℕ) f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (j+2) f x‖ ≤ D*(h^k)⁻¹)
    (x : Pair) (ha : ∀ y, dist y x ≤ h^(N+k) →
      ‖iteratedFDeriv ℝ j f y‖ ≤ C*h^(N+(N+k))) :
    ‖iteratedFDeriv ℝ (j+1) f x‖ ≤ (D+2*C)*h^N := by
  have hf' : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast (show j < j+2 by omega))
  have hg : Differentiable ℝ (iteratedFDeriv ℝ (j+1) f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (j+1))
  have h₂ (u v) : ‖fderiv ℝ (iteratedFDeriv ℝ j f) u - fderiv ℝ (iteratedFDeriv ℝ j f) v‖ ≤
      D*(h^k)⁻¹ * ‖u-v‖ := by
    have he (z) : ‖fderiv ℝ (iteratedFDeriv ℝ (j+1) f) z‖ ≤ D*(h^k)⁻¹ := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hb z
    have hi := (convex_univ : Convex ℝ (univ : Set Pair)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg z) (fun z _ => he z) (mem_univ v) (mem_univ u)
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,Function.comp_apply,
      ← dist_eq_norm,LinearIsometryEquiv.dist_map,dist_eq_norm] at hi
    exact hi
  rw [← norm_fderiv_iteratedFDeriv]
  refine (local_interpolation hf' (by positivity) (by positivity)
    (show 0 < h^(N+k) by positivity) h₂ x ha).trans_eq ?_
  rw [pow_add h N (N+k),pow_add h N k]
  field_simp <;> ring

variable {ι : ℝ → Type} {W : (h : ℝ) → ι h → Pair → ℂ}

/-- No common threshold in the order of differentiation is required. -/
def Polynomial (W : (h : ℝ) → ι h → Pair → ℂ) : Prop :=
  ∀ j : ℕ, ∃ (k : ℕ) (D : ℝ), 0 < k ∧ 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ i, ContDiff ℝ j (W h i) ∧
      ∀ x, ‖iteratedFDeriv ℝ j (W h i) x‖ ≤ D*(h^k)⁻¹

theorem Polynomial.interior (hw : Polynomial W)
    {R : (h : ℝ) → ι h → Set Pair}
    (hz : ∀ N : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, ∀ x ∈ R h i, ‖W h i x‖ ≤ h^N)
    (j N : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i x,
      closedBall x r ⊆ R h i → ‖iteratedFDeriv ℝ j (W h i) x‖ ≤ C*h^N := by
  induction j generalizing r N with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hz N] with h hh i x hx
    rw [norm_iteratedFDeriv_zero,one_mul]
    exact hh i x (hx (mem_closedBall_self hr.le))
  | succ j ih =>
    obtain ⟨k,D,hk,hD,ht⟩ := hw (j+2)
    obtain ⟨C,hC,hs⟩ := ih (N+(N+k)) (half_pos hr)
    refine ⟨D+2*C,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin,ht,hs,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))]
      with h hh hb ha hsmall hu i x hx
    have hp : 0 < h := hh
    have hs' : h^(N+k) ≤ r/2 := by
      have he : h^(N+k) ≤ h^1 :=
        pow_le_pow_of_le_one hp.le (show h < 1 from hu).le (by omega)
      rw [pow_one] at he
      exact he.trans (show h < r/2 from hsmall).le
    apply local_step hp hC hD j N k (hb i).1 (hb i).2
    intro y hy
    apply ha i y
    intro z hz'
    exact hx (mem_closedBall.mpr ((dist_triangle z y x).trans
      ((add_le_add (mem_closedBall.mp hz') (hy.trans hs')).trans_eq (add_halves r))))

/-- The global support bound extends the safe region past the disk.
Only the restriction of each continuous escape function to a fixed
compact set is used to find a uniform *spatial* margin. -/
theorem safe_margin {M : ℕ} (F : Fin M → Plane → ℝ) (hf : ∀ j, Continuous (F j))
    {γ : ℝ} (hg : 0 < γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ j (x : Pair), F j x.2 < F j x.1 + γ →
      closedBall x r ⊆ {y : Pair |
        2 < ‖y.1‖ ∨ 2 < ‖y.2‖ ∨ F j y.2 < F j y.1 + 2*γ} := by
  let f (j : Fin M) (x : Pair) := F j x.2 - F j x.1
  have hc (j) : Continuous (f j) := ((hf j).comp continuous_snd).sub ((hf j).comp continuous_fst)
  choose d hd hδ using fun j =>
    Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0:Pair) 3).uniformContinuousOn_of_continuous
        (hc j).continuousOn) γ hg
  obtain ⟨a,ha,had⟩ := Arc.common_small d hd
  refine ⟨min 1 (a/2),by positivity,?_⟩
  intro j x hx y hy
  by_cases h₁ : 2 < ‖y.1‖
  · exact Or.inl h₁
  by_cases h₂ : 2 < ‖y.2‖
  · exact Or.inr (Or.inl h₂)
  have hy' : dist y 0 ≤ 2 := by
    rw [Prod.dist_eq]
    exact max_le (by simpa using le_of_not_gt h₁) (by simpa using le_of_not_gt h₂)
  have he := le_min_iff.mp (mem_closedBall.mp hy)
  have hx' : dist x 0 ≤ 3 := by
    rw [dist_comm y x] at he
    linarith [dist_triangle x y 0]
  have h := hδ j y (mem_closedBall.mpr (show dist y 0 ≤ 3 by linarith))
    x (mem_closedBall.mpr hx') (he.2.trans_lt ((half_lt_self ha).trans_le (had j)))
  rw [Real.dist_eq,abs_lt] at h
  unfold f at h
  exact Or.inr (Or.inr (by linarith))

#print axioms local_interpolation
#print axioms Polynomial.interior
#print axioms safe_margin
end Helmholtz.Nontrapping.ShellGain.Late.LongJets
end
