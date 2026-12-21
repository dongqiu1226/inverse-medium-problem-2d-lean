import Helmholtz.P1Angular

/-! Section 6, lines 2298–2304, 2483–2484, C.
Lift angular estimates to genuine derivatives of S, rather than norms
of an arbitrary measurable kernel representative. -/
noncomputable section
open ContinuousLinearMap MeasureTheory Filter
open scoped Topology
namespace Helmholtz.Instability.P1HS

theorem differentiate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {n : ℕ} {f : ℝ → E} {x : ℝ} (h : ContDiffAt ℝ n f x) :
    iteratedDeriv n (fun t => L (f t)) x = L (iteratedDeriv n f x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he : deriv (fun t => L (f t)) =ᶠ[𝓝 x] fun t => L (deriv f t) := by
      filter_upwards [h.eventually (by simp)] with y hy
      exact (L.hasFDerivAt.comp_hasDerivAt y (hy.differentiableAt
        (by simp)).hasDerivAt).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq n, iteratedDeriv_succ']
    exact ih (h.derivWithin (by simp))

variable {ι Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (b : HilbertBasis ι ℂ (Waves μ)) [Countable ι]

theorem identify {A : Waves μ →L[ℂ] Waves μ} {F : Kernel Ω}
    (h : ∀ g, (A g : Ω → ℂ) =ᵐ[μ] fun x => ∫ y, F x y * g y ∂μ) :
    includeHS b (kernelMap μ b F) = A := by
  apply eq_of_columns b
  intro i
  rw [column]
  change embed μ (response μ F (b i)) = A (b i)
  apply Lp.ext
  filter_upwards [embed_ae μ (response μ F (b i)), h (b i)] with x hx hy
  rw [hx, hy, response_eq]

theorem jet {S : ℝ → Waves μ →L[ℂ] Waves μ} {F : ℝ → Kernel Ω}
    {n : ℕ} {t : ℝ} (hn : 0 < n) (hf : ContDiffAt ℝ n F t)
    (hs : ∀ᶠ u in 𝓝 t, ∀ g, ((S u - 1) g : Ω → ℂ) =ᵐ[μ]
      fun x => ∫ y, F u x y * g y ∂μ) :
    includeHS b (kernelMap μ b (iteratedDeriv n F t)) = iteratedDeriv n S t := by
  let L := (includeHS b).comp (kernelMap μ b)
  have he : S =ᶠ[𝓝 t] fun u => 1 + L (F u) := by
    filter_upwards [hs] with u hu
    change S u = 1 + includeHS b (kernelMap μ b (F u))
    rw [identify μ b hu, add_comm, sub_add_cancel]
  rw [he.iteratedDeriv_eq n, iteratedDeriv_const_add hn]
  exact (differentiate L hf).symm

theorem directional {S : ℝ → Waves μ →L[ℂ] Waves μ} {F : ℝ → Kernel Ω}
    {n : ℕ} {t M : ℝ} (hn : 0 < n) (hf : ContDiffAt ℝ n F t)
    (hs : ∀ᶠ u in 𝓝 t, ∀ g, ((S u - 1) g : Ω → ℂ) =ᵐ[μ]
      fun x => ∫ y, F u x y * g y ∂μ)
    (hm : 0 ≤ M) (h : ∀ x y, ‖iteratedDeriv n (fun u => F u x y) t‖ ≤ M) :
    ∃ v : Columns ι (Waves μ), includeHS b v = iteratedDeriv n S t ∧
      ‖v‖ ≤ μ.real Set.univ * M := by
  refine ⟨_, jet μ b hn hf hs, (kernel_bound μ b _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply (ContinuousMap.norm_le _ hm).mpr
  intro x
  apply (ContinuousMap.norm_le _ hm).mpr
  intro y
  let L : Kernel Ω →L[ℝ] ℂ :=
    (ContinuousMap.evalCLM ℝ y).comp (ContinuousMap.evalCLM ℝ x)
  change ‖L (iteratedDeriv n F t)‖ ≤ M
  rw [← differentiate L hf]
  exact h x y

#print axioms differentiate
#print axioms identify
#print axioms jet
#print axioms directional
end Helmholtz.Instability.P1HS

