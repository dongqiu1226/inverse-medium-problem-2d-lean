import WFB1JacobiSolve
import WFB1TwoJets

/-!
Class C, Lemma 5.5, source/main.tex 1640–1659. Construct b₁ from D=d/ρ
and the curvature K evaluated on a normalized ray. The hypotheses on
D and K are local two-jet bounds. The small radius and the bound on b₁
are chosen before the functions or the evaluation point.
-/
noncomputable section
namespace Helmholtz.WFB1.Jacobi
open Helmholtz.P1S5Polar Filter Metric
open scoped unitInterval Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

def endpointForm : Path →L[ℝ] Path →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Path Path ℝ (-(ContinuousMap.evalCLM ℝ (1:I) :
    Path →L[ℝ] ℝ))).comp weighted

theorem endpointForm_apply (A Y : Path) :
    endpointForm A Y = -(weighted A Y 1) := rfl

theorem endpointForm_norm (A Y : Path) : ‖endpointForm A Y‖ ≤ ‖A‖ * ‖Y‖ := by
  rw [endpointForm_apply, norm_neg]
  exact ((weighted A Y).norm_coe_le_norm 1).trans (((weighted A).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (weighted_bound _) (norm_nonneg _)))

def correction (r : ℝ) (A : Path) := endpointForm A (solve ((r*r) • A))

theorem endpoint_expansion {r : ℝ} {A : Path} (h : IsUnit (system ((r*r) • A))) :
    solve ((r*r) • A) 1 = 1 + r*r*correction r A := by
  have he := congrArg (fun Y : Path ↦ Y 1) (solve_eq h)
  let Y := solve ((r*r) • A)
  change Y 1 = 1 - weighted ((r*r) • A) Y 1 at he
  change Y 1 = 1 + r*r*endpointForm A Y
  rw [he, endpointForm_apply, map_smul, smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, mul_neg, sub_eq_add_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem bounded_form {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : F →L[ℝ] F →L[ℝ] ℝ) (ht : ∀ A Y, ‖T A Y‖ ≤ ‖A‖ * ‖Y‖)
    {A Y : E → F} {a b : ℝ} {x : E} (ha : Bounded a A x) (hb : Bounded b Y x) :
    Bounded (4*a*b) (fun y ↦ T (A y) (Y y)) x := by
  apply bounded_bilinear T _ ha hb
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (ht z)

theorem choose_radius (M η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (A : Path), |r| < δ → ‖A‖ ≤ M → ‖(r*r) • A‖ < η := by
  have hc : Continuous (fun r : ℝ ↦ ‖r*r‖ * M) := by fun_prop
  have he : ∀ᶠ r : ℝ in 𝓝 0, ‖r*r‖ * M < η :=
    hc.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa using hη))
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ,hδ,fun r A hr hA ↦ ?_⟩
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_lt
    (hb (mem_ball_zero_iff.mpr (by rwa [Real.norm_eq_abs])))

theorem uniform_correction (B : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ (r D : E → ℝ) (K : E → Path) (x : E),
      Bounded B r x → Bounded B D x → Bounded B K x → |r x| < δ →
      let A := fun y ↦ (D y * D y) • K y
      let F := fun y ↦ (r y * r y) • A y
      Bounded C (fun y ↦ correction (r y) (A y)) x ∧
      ‖F x‖ < 1 ∧ 1/2 ≤ solve (F x) 1 ∧
      solve (F x) 1 = 1 + r x * r x * correction (r x) (A x) := by
  obtain ⟨η,L,hη,_,hl⟩ := near_zero_bound (solve_regular (system_unit (F:=0) (by simp)))
  let M := 4*(4*B*B)*B
  let N := 4*(4*B*B)*M
  obtain ⟨δ,hδ,hsmall⟩ := choose_radius M (min η (1/4)) (by positivity)
  refine ⟨δ,4*M*(2*L*(N+1)^2),hδ,?_⟩
  intro r D K x hr hd hk hδ' A F
  have hA : Bounded M A x := bounded_scale (hd.mul hd) hk
  have hF : Bounded N F x := bounded_scale (hr.mul hr) hA
  have h : ‖F x‖ < min η (1/4) := hsmall _ _ hδ' hA.value
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have h₃ : ‖F x‖ < 1 := h₂.trans (by norm_num)
  exact ⟨bounded_form (F:=Path) endpointForm endpointForm_norm hA ((hl _ h₁).comp hF),
    h₃,solve_endpoint h₂.le,endpoint_expansion (system_unit h₃)⟩

#print axioms endpointForm_apply
#print axioms endpointForm_norm
#print axioms endpoint_expansion
#print axioms choose_radius
#print axioms uniform_correction
end Helmholtz.WFB1.Jacobi
end
