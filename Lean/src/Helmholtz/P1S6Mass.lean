import Helmholtz.P1S6Portion

/-! Section 6. Integral inequalities and the full modal part of the shift estimate. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {f g ψ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {q ξ B : ℝ} {m : ℕ}

theorem Test.mul_const (hf : Test f) (c : ℂ) : Test (fun y => c*f y) :=
  ⟨contDiff_const.mul hf.smooth,hf.compact.mul_left⟩

theorem Test.sub (hf : Test f) (hg : Test g) : Test (fun y => f y - g y) :=
  ⟨hf.smooth.sub hg.smooth,hf.compact.sub hg.compact⟩

theorem Test.add (hf : Test f) (hg : Test g) : Test (fun y => f y + g y) :=
  ⟨hf.smooth.add hg.smooth,hf.compact.add hg.compact⟩

theorem Test.sq_integrable (hf : Test f) : Integrable (fun y => ‖f y‖^2) := by
  simp only [sq]
  exact (hf.smooth.continuous.norm.mul hf.smooth.continuous.norm).integrable_of_hasCompactSupport
    hf.compact.norm.mul_left

theorem mass_scale (f : ℝ → ℂ) (c : ℂ) :
    mass (fun y => c*f y) = ‖c‖^2 * mass f := by
  unfold mass
  simp_rw [norm_mul,mul_pow,integral_const_mul]

theorem mass_flip (f : ℝ → ℂ) : mass (fun y => f (-y)) = mass f :=
  integral_neg_eq_self (fun y => ‖f y‖^2) volume

theorem Test.mass_add (hf : Test f) (hg : Test g) :
    mass (fun y => f y + g y) ≤ 2 * mass f + 2 * mass g := by
  unfold mass
  have hh := hf.add hg
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hf.sq_integrable.const_mul 2) (hg.sq_integrable.const_mul 2)]
  refine integral_mono hh.sq_integrable
    ((hf.sq_integrable.const_mul 2).add (hg.sq_integrable.const_mul 2)) (fun y => ?_)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f y) (g y)) 2).trans
    (by nlinarith [sq_nonneg (‖f y‖-‖g y‖)])

theorem Test.mass_sub (hf : Test f) (hg : Test g) :
    mass (fun y => f y - g y) ≤ 2 * mass f + 2 * mass g := by
  have hh := hf.mass_add (hg.mul_const (-1))
  rw [mass_scale] at hh
  simpa [sub_eq_add_neg] using hh

theorem Patch.modal_sum_step (hw : Patch w) (hψ : Test ψ) (hξ : 0 ≤ ξ)
    (hm : (m:ℝ) ≤ q) (hB : 0 ≤ B)
    (hs : ∀ t ∈ Icc (0:ℝ) π, mass (row ξ ψ (travel t (helm q w))) ≤ B) :
    ξ^2 * mass (row ξ ψ (delta q w)) ≤ ξ^2 * tail q m (row ξ ψ (delta q w)) +
      m * (2*π^2*B) + 2 * mass (row ξ (deriv ψ) (delta q w)) := by
  have hh := Finset.sum_le_sum (s:=Finset.range m) (fun j hj =>
    hw.portion_step hψ hξ hm (Finset.mem_range.mp hj) hB hs)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,← Finset.mul_sum] at hh
  have ht := (hw.delta_patch q).row_test ξ hψ
  have ht' := (hw.delta_patch q).row_test ξ hψ.d
  rw [ht.parseval hm,mul_add]
  linarith [ht'.sum_le hm]

#print axioms Test.mul_const
#print axioms Test.sub
#print axioms Test.add
#print axioms Test.sq_integrable
#print axioms mass_scale
#print axioms mass_flip
#print axioms Test.mass_add
#print axioms Test.mass_sub
#print axioms Patch.modal_sum_step
end Helmholtz.Instability.P1Strip
