import CoPlanePolar

/-! Lemma 5.7, source lines 1891–1904. Uniform Schur constants with the
radius chosen before frequency and center. Swapping x and z gives the very
same bound on columns. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate
namespace Helmholtz.Paper.Schur
open Helmholtz.Concentration

theorem radial_schur {R : ℝ} (hr : 1 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k → ∀ x ∈ ball (0:Plane) R,
      IntegrableOn (fun z ↦ err k ‖x-z‖) (ball (0:Plane) R) ∧
      (∫ z in ball (0:Plane) R, err k ‖x-z‖) ≤ C/k ∧
      IntegrableOn (fun z ↦ ‖x-z‖⁻¹) (ball (0:Plane) R) ∧
      (∫ z in ball (0:Plane) R, ‖x-z‖⁻¹) ≤ C := by
  have hd : 0 < 2*R := by linarith
  have hC : 0 ≤ polarFactor * (2*R+10) :=
    mul_nonneg polar_nonneg (by linarith)
  refine ⟨polarFactor*(2*R+10)+1,by linarith,?_⟩
  intro k hk x hx
  have hk' : 0 < k := by linarith
  obtain ⟨hb,hb'⟩ := budget_mass hk' hd
  obtain ⟨hi,hj⟩ := radial_to_disk (f:=err k) (b:=fun r ↦ budget k (2*R) r / k)
    hx (err_measurable k) (fun r h ↦ err_nonneg hk'.le h) (hb.div_const k)
    (fun r ↦ div_nonneg (budget_nonneg hk' hd r) hk'.le)
    (fun r h ↦ (le_div_iff₀ hk').mpr (by
      rw [mul_comm]
      exact (budget_bounds hk' hd h).1))
  obtain ⟨hf,hg⟩ := radial_to_disk (f:=fun r ↦ r⁻¹) hx (by fun_prop)
    (fun r h ↦ inv_nonneg.mpr h) hb (budget_nonneg hk' hd)
    (fun r h ↦ (budget_bounds hk' hd h).2)
  rw [integral_div,hb',← mul_div_assoc] at hj
  rw [hb'] at hg
  exact ⟨hi,hj.trans (div_le_div_of_nonneg_right (by linarith) hk'.le),
    hf,hg.trans (by linarith)⟩

#print axioms radial_schur
end Helmholtz.Paper.Schur
end
