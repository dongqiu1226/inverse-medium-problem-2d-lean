import GeRowChain

/-!
Appendix B.2, lines 2990–3001. Classification A.
Real normalized derivatives at an arbitrary metric parameter, using
the finite Leibniz rule already proved for complex-valued functions.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def rc (f : ℝ → ℝ) (s : ℝ) (n : ℕ) :=
  iteratedDeriv n f s / (n.factorial:ℝ)

variable {f g : ℝ → ℝ} {s : ℝ} {N k : ℕ}

theorem rc_cast (hf : NearC N f s) (hk : k ≤ N) :
    nc (fun u ↦ (f u:ℂ)) s k = (rc f s k : ℂ) := by
  let A := fun (j : ℕ) (u : ℝ) ↦ ((iteratedDeriv j f u : ℝ) : ℂ) / (j.factorial:ℂ)
  have h₀ : A 0 =ᶠ[𝓝 s] (fun u ↦ (f u:ℂ)) := by simp [A]
  have h₁ : ∀ᶠ u in 𝓝 s, ∀ j < N, HasDerivAt (A j) (((j+1:ℕ):ℂ)*A (j+1) u) u := by
    filter_upwards [line_regular straight_id hf] with u hu
    intro j hj
    have he : ((j+1:ℕ):ℂ)*A (j+1) u =
        ((deriv (iteratedDeriv j f) u : ℝ) : ℂ)/(j.factorial:ℂ) := by
      unfold A
      rw [iteratedDeriv_succ,Nat.factorial_succ,Nat.cast_mul]
      field_simp [fact_ne j,step_ne j]
    rw [he]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hu j hj).hasDerivAt).div_const _
  rw [realize A h₀ h₁ k hk]
  simp [rc,A]

theorem rc_zero (f : ℝ → ℝ) (s : ℝ) : rc f s 0 = f s := by simp [rc]

theorem rc_const (a s : ℝ) (k : ℕ) :
    rc (fun _ ↦ a) s k = if k = 0 then a else 0 := by
  apply Complex.ofReal_injective
  have h : NearC k (fun _ : ℝ ↦ a) s := NearC.of_contDiff contDiff_const _
  rw [← rc_cast h le_rfl,nc_const]
  split <;> simp

theorem rc_congr (h : f =ᶠ[𝓝 s] g) (k : ℕ) : rc f s k = rc g s k := by
  have he : ∀ i, iteratedDeriv i f =ᶠ[𝓝 s] iteratedDeriv i g := by
    intro i
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [iteratedDeriv_succ,iteratedDeriv_succ]
      filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
      exact Filter.EventuallyEq.deriv_eq hy
  exact congrArg (fun a : ℝ ↦ a/(k.factorial:ℝ)) (he k).eq_of_nhds

theorem rc_shift (f : ℝ → ℝ) (s : ℝ) (k : ℕ) :
    rc (deriv f) s k = ((k+1:ℕ):ℝ) * rc f s (k+1) := by
  have he : iteratedDeriv k (deriv f) = iteratedDeriv (k+1) f := by
    induction k with
    | zero => simp [iteratedDeriv_one]
    | succ n ih => rw [iteratedDeriv_succ,ih,← iteratedDeriv_succ]
  rw [rc,rc,he,Nat.factorial_succ,Nat.cast_mul]
  field_simp

theorem NearC.rc_add (hf : NearC N f s) (hg : NearC N g s) (hk : k ≤ N) :
    rc (fun u ↦ f u + g u) s k = rc f s k + rc g s k := by
  have ht : NearC N (fun u ↦ f u + g u) s := by
    filter_upwards [hf,hg] with u hu hv
    exact hu.add hv
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← rc_cast ht hk,← rc_cast hf hk,← rc_cast hg hk]
  simp only [Complex.ofReal_add]
  exact nc_add hf.cast.smooth_line hg.cast.smooth_line hk

theorem NearC.rc_mul (hf : NearC N f s) (hg : NearC N g s) (hk : k ≤ N) :
    rc (fun u ↦ f u * g u) s k =
      ∑ i ∈ Finset.range (k+1), rc f s i * rc g s (k-i) := by
  have ht : NearC N (fun u ↦ f u * g u) s := by
    filter_upwards [hf,hg] with u hu hv
    exact hu.mul hv
  apply Complex.ofReal_injective
  rw [← rc_cast ht hk,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  rw [nc_mul hf.cast.smooth_line hg.cast.smooth_line hk]
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ := Finset.mem_range.mp hi
  rw [rc_cast hf (by omega : i ≤ N),rc_cast hg (by omega : k-i ≤ N)]

theorem NearC.rc_scale (hf : NearC N f s) (hk : k ≤ N) (a : ℝ) :
    rc (fun u ↦ a * f u) s k = a * rc f s k := by
  have h : NearC N (fun _ : ℝ ↦ a) s := NearC.of_contDiff contDiff_const _
  rw [h.rc_mul hf hk,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos k))]
  · simp [rc_const]
  · intro i _ hi
    simp [rc_const,hi]

#print axioms rc_cast
#print axioms rc_zero
#print axioms rc_const
#print axioms rc_congr
#print axioms rc_shift
#print axioms NearC.rc_add
#print axioms NearC.rc_mul
#print axioms NearC.rc_scale
end Helmholtz.Concentration.BTwo.Ge
end
