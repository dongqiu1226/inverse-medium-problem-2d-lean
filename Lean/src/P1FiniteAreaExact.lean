import FiniteAreaProof

/- Appendix B.1. Both integrals are ordinary absolutely convergent integrals.
The derivative bound is tested on all tuples of unit vectors, including
coordinate tuples in arbitrary order and the empty tuple. -/
noncomputable section
open MeasureTheory Set
namespace Helmholtz.Concentration.Lines

theorem line_absolute {c : ℝ} {r D : ℕ} {q : Plane → ℝ} {G : Plane → ℂ}
    (hw : AreaWitness c r D q G) (s : Plane) :
    Integrable (fun x : ℝ => q !₂[x, s 1 + s 0 * x]) volume := by
  have hc : Continuous (fun x : ℝ => !₂[x, s 1 + s 0 * x]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun x : ℝ => ![x, s 1 + s 0 * x]) (continuous_pi ?_)
    intro i
    fin_cases i <;> simp <;> fun_prop
  apply (hw.2.1.continuous.comp hc).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -c) (b := c))
  intro x hx
  have h : |(!₂[x, s 1 + s 0 * x] : Plane) 0| ≤ c :=
    hw.2.2.2.1 (subset_tsupport q hx)
  exact abs_le.mp (by simpa using h)

theorem finite_area_exact (c : ℝ) (hc : 0 < c) (_ : c < 1/32)
    (r D : ℕ) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ), AreaWitness c r D q G ∧
      (∀ s : Plane, Integrable (fun x : ℝ => q !₂[x, s 1 + s 0 * x]) volume) ∧
      Integrable G volume ∧
      (∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane, ∀ v : Fin i → Plane,
        (∀ j, ‖v j‖ ≤ 1) →
        ‖iteratedFDeriv ℝ i G z v‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹) := by
  have h := constructed_area hc hr hD
  refine ⟨_, _, h, line_absolute h, candidate_integrable hc (by omega), ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2.2.2.2.2.2.2.2
  refine ⟨C,hC,?_⟩
  intro i hi z v hv
  apply le_trans (ContinuousMultilinearMap.le_opNorm _ v)
  apply le_trans _ (hb i hi z)
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
    (fun _ _ => norm_nonneg _) (fun j _ => hv j))

#print axioms line_absolute
#print axioms finite_area_exact
end Helmholtz.Concentration.Lines
end
