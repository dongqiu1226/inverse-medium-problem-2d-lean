import CnSpacingProduct

/-!
Proposition 3.3, lines 714–721. Remove the interpolation zeros one by one.
Only division by a single root of an entire function and the maximum modulus
principle are used as classical inputs. The resulting exponent is N+1.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


def RootDivision : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ a : ℂ, f a = 0 →
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (z-a)*g z

def DiskMaximum : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ R : ℝ, 0 < R → ∀ M : ℝ,
    (∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M) → ‖f 0‖ ≤ M

variable {K R M : ℝ} {X : ℕ → ℝ} {f : ℂ → ℂ}

theorem circle_quotient {a : ℝ} {g : ℂ → ℂ} (hK : K < R) (ha : |a| ≤ K)
    (h : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M) (he : ∀ z, f z = (z-(a:ℂ))*g z) :
    ∀ z : ℂ, ‖z‖ = R → ‖g z‖ ≤ M/(R-K) := by
  intro z hz
  have ht : R-K ≤ ‖z-(a:ℂ)‖ := by
    have hh := norm_sub_norm_le z (a:ℂ)
    rw [hz,Complex.norm_real,Real.norm_eq_abs] at hh
    linarith
  have hb := h z hz
  rw [he,norm_mul] at hb
  rw [le_div_iff₀ (sub_pos.mpr hK),mul_comm]
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans hb

theorem many_zeros (hd : RootDivision) (hm : DiskMaximum) (hK : 0 < K) (hR : K < R)
    (s : Finset ℕ) (hX : ∀ i ∈ s, |X i| ≤ K)
    (hi : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i ≠ X j)
    (hf : Differentiable ℂ f) (hv : ∀ i ∈ s, f (X i:ℂ) = 0)
    (h : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M) :
    ‖f 0‖ ≤ M * (K/(R-K))^s.card := by
  induction s using Finset.induction_on generalizing f M with
  | empty =>
    simpa using hm f hf R (hK.trans hR) M h
  | @insert i s his ih =>
    have h₀ := Finset.mem_insert_self i s
    have hs (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    obtain ⟨g,hg,he⟩ := hd f hf (X i) (hv _ h₀)
    have hz (j) (hj : j ∈ s) : g (X j:ℂ) = 0 := by
      have h₁ := hv j (hs _ hj)
      rw [he] at h₁
      have hne : X j ≠ X i := hi j (hs _ hj) i h₀ (by rintro rfl; contradiction)
      exact (mul_eq_zero.mp h₁).resolve_left
        (sub_ne_zero.mpr (by exact_mod_cast hne : (X j:ℂ) ≠ (X i:ℂ)))
    have hh := ih (fun j hj ↦ hX _ (hs _ hj))
      (fun j hj l hl ↦ hi j (hs _ hj) l (hs _ hl)) hg hz
      (circle_quotient hR (hX i h₀) h he)
    rw [he,norm_mul,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      Finset.card_insert_of_notMem his,pow_succ]
    apply (mul_le_mul (hX i h₀) hh (norm_nonneg _) hK.le).trans_eq
    ring

#print axioms circle_quotient
#print axioms many_zeros

end Helmholtz.Direct.Interpolation
end
