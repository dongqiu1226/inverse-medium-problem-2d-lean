import WFB0Comparison
import GeSegmentInverse

/- Energy conservation for the affine shooting equation, derived on
the open segment. Continuity at the two endpoints suffices. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Set MeasureTheory Metric Helmholtz.Concentration.Virial
open scoped RealInnerProductSpace

structure Shot (m : Plane → ℝ) (X P : ℝ → Plane) : Prop where
  curve : path (X 0) (X 1) X
  momentum : ContinuousOn P seg
  speed : ∀ t ∈ seg, ‖velocity X t‖ ≤ 1
  pairing : ∀ t ∈ seg, P t = m (X t) • velocity X t
  force : ∀ t ∈ interiorTime, ∃ D, HasDerivAt P D t ∧ ∀ b : Plane,
    2 * ⟪D,b⟫ = fderiv ℝ m (X t) b * ‖velocity X t‖^2

variable {m : Plane → ℝ} {X P : ℝ → Plane}

def initialEnergy (m : Plane → ℝ) (X P : ℝ → Plane) := ‖P 0‖^2 / m (X 0)

theorem Shot.constant (h : Shot m X P) (hf : FlatOnDisk m)
    (hm : ∀ x ∈ K, DifferentiableAt ℝ m x) (t : ℝ) (ht : t ∈ seg) :
    initialEnergy m X P = m (X t) * ‖velocity X t‖^2 := by
  have hp (s : ℝ) (hs : s ∈ seg) : 0 < m (X s) := by
    linarith [hf.lower _ (h.curve.2.2.2 hs)]
  let F := fun s => ‖P s‖^2 / m (X s)
  have hF : onInterval F (fun _ => 0) := by
    refine ⟨(h.momentum.norm.pow 2).div (hf.cont.comp h.curve.1.continuousOn h.curve.2.2.2)
      (fun s hs => (hp s hs).ne'),?_⟩
    intro s hs
    have hi := inside hs
    obtain ⟨D,hD,hb⟩ := h.force s hs
    have h₁ := (hm _ (h.curve.2.2.2 hi)).hasFDerivAt.comp_hasDerivAt s
      (interior_velocity h.curve hs)
    have h₂ : HasDerivAt (fun a => ‖P a‖^2) (2 * ⟪D,P s⟫) s := by
      have hh := hD.inner ℝ hD
      rw [real_inner_comm D (P s),← two_mul] at hh
      simpa only [real_inner_self_eq_norm_sq] using hh
    convert! h₂.div h₁ (hp s hi).ne' using 1
    simp only [Function.comp_apply]
    rw [hb,h.pairing s hi,map_smul,smul_eq_mul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have ha := hF.osc (M := 0) (by intros; simp) (left_mem_Icc.mpr zero_le_one) ht
  have he : F t = F 0 := sub_eq_zero.mp (abs_nonpos_iff.mp ha)
  change F 0 = _
  rw [← he]
  unfold F
  rw [h.pairing t ht,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hh := hp t ht
  field_simp

theorem Shot.positive (h : Shot m X P) (hf : FlatOnDisk m)
    (hm : ∀ x ∈ K, DifferentiableAt ℝ m x) (hne : X 0 ≠ X 1) :
    0 < initialEnergy m X P := by
  by_contra! hn
  have hv (s : ℝ) (hs : s ∈ interiorTime) : HasDerivAt X 0 s := by
    have hp : 0 < m (X s) := by linarith [hf.lower _ (h.curve.2.2.2 (inside hs))]
    have hz : velocity X s = 0 := by
      by_contra hv
      rw [h.constant hf hm s (inside hs)] at hn
      exact hn.not_gt (mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hv)))
    rw [← hz]
    exact interior_velocity h.curve hs
  have he := vector_step h.curve.1.continuousOn hv (t := 1) ⟨zero_le_one,le_rfl⟩
  rw [smul_zero,sub_eq_zero] at he
  exact hne he.symm

theorem Shot.arc (h : Shot m X P) (hf : FlatOnDisk m)
    (hm : ∀ x ∈ K, DifferentiableAt ℝ m x) (hne : X 0 ≠ X 1) :
    AffineArc m X P (Real.sqrt (initialEnergy m X P)) := by
  refine ⟨h.curve,h.momentum,h.speed,?_,fun t ht => ⟨h.pairing _ (inside ht),h.force _ ht⟩⟩
  intro t ht
  rw [Real.sq_sqrt (h.positive hf hm hne).le,h.constant hf hm t ht]

#print axioms Shot.constant
#print axioms Shot.positive
#print axioms Shot.arc
end Helmholtz.Concentration.BTwo.Ge
end

