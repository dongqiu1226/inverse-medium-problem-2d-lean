import Helmholtz.P1S6Upstream

/-! Lemma 6.2, lines 2310–2332. Class C. Compactness converts pointwise shrinking neighborhoods to a single spatial multiplier equal to one on the observation set. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


variable {t : ℕ → ℝ} {u : ℕ → Waves area} {S : Set ℂ}

theorem Negligible.bounded (hu : Negligible t u)
    {R : ℕ → LocalOp} {C : ℝ} (hc : 0 ≤ C) (hR : ∀ i, ‖R i‖ ≤ C) :
    Negligible t (fun i => R i (u i)) := by
  intro d
  obtain ⟨D,hD⟩ := hu d
  refine ⟨C*D,?_⟩
  filter_upwards [hD] with i hi
  rw [mul_assoc]
  exact ((R i).le_opNorm _).trans (mul_le_mul (hR i) hi (norm_nonneg _) hc)

theorem merge_spatial (φ ψ : C(ℂ,ℝ)) (f : Waves area) :
    spatial (φ+ψ-φ*ψ) f = spatial φ f + spatial ψ f - spatial φ (spatial ψ f) := by
  unfold spatial
  apply Lp.ext
  let X := pointwise area (value φ)
  let Y := pointwise area (value ψ)
  filter_upwards [pointwise_ae area (value (φ+ψ-φ*ψ)) f,
    Lp.coeFn_sub (X f + Y f) (X (Y f)),Lp.coeFn_add (X f) (Y f),
    pointwise_ae area (value φ) f,pointwise_ae area (value ψ) f,
    pointwise_ae area (value φ) (Y f)] with z h₁ h₂ h₃ h₄ h₅ h₆
  unfold X Y at *
  rw [h₁,h₂,Pi.sub_apply,h₃,Pi.add_apply,h₄,h₆,h₅]
  simp only [value,ContinuousMap.coe_mk,ContinuousMap.sub_apply,ContinuousMap.add_apply,
    ContinuousMap.mul_apply,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

def Captured (t : ℕ → ℝ) (u : ℕ → Waves area) (S : Set ℂ) :=
  ∃ φ : C(ℂ,ℝ), (∀ x ∈ S, φ x = 1) ∧ Negligible t (fun i => spatial φ (u i))

theorem capture_compact (hs : IsCompact S) (hu : ∀ x ∈ S, Quiet t u x) :
    Captured t u S := by
  refine hs.induction_on (p:=Captured t u) ?_ ?_ ?_ ?_
  · refine ⟨0,fun _ h => False.elim h,fun _ => ⟨0,Eventually.of_forall fun i => ?_⟩⟩
    have he : spatial 0 (u i) = 0 := by
      apply Lp.ext
      filter_upwards [pointwise_ae area (value 0) (u i),Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=area)]
        with z hz hh
      rw [spatial,hz,hh]
      simp [value]
    simp only [he,norm_zero,zero_mul,le_refl]
  · rintro D E h ⟨φ,hφ,h₁⟩
    exact ⟨φ,fun x hx => hφ x (h hx),h₁⟩
  · rintro D E ⟨φ,hφ,h₁⟩ ⟨ψ,hψ,h₂⟩
    refine ⟨φ+ψ-φ*ψ,?_,?_⟩
    · intro z hz
      rcases hz with hz|hz
      · simp [hφ _ hz]
      simp [hψ _ hz]
    have h₃ := h₂.bounded (R:=fun _ => spatial φ) (norm_nonneg _) (fun _ => le_rfl)
    intro d
    simp_rw [merge_spatial]
    exact ((h₁.add h₂) d).sub (h₃ d)
  intro x hx
  obtain ⟨r,hr,h⟩ := hu x hx
  obtain ⟨φ,hφ,hc,hφs,he⟩ := bigger_bump (half_pos hr) (half_lt_self hr) x
  refine ⟨Metric.closedBall x (r/2),mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds x (half_pos hr)),φ,he,h φ hφ hc ?_⟩
  exact hφs.trans (Metric.closedBall_subset_closedBall (by linarith))


#print axioms Negligible.bounded
#print axioms merge_spatial
#print axioms Captured
#print axioms capture_compact
end Cone
end Helmholtz.Instability.P1HS

