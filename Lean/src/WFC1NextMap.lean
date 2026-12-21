import WFC1NextDensity

/- Restricting and extending by zero across a chart is linear on L²
only after checking that null sets stay null in the required direction. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff ENNReal
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} {μ : Measure Z} {B : Set Z} {g : Z → X} {C : ℝ}

def ControlledChart (ν : Measure X) (μ : Measure Z) (B : Set Z) (g : Z → X) (C : ℝ) : Prop :=
  MeasurableSet B ∧ Measurable g ∧ 0 ≤ C ∧
  (∀ u v : X → ℂ, Measurable u → Measurable v → u =ᵐ[ν] v →
    ∀ᵐ z ∂μ, z ∈ B → u (g z) = v (g z)) ∧
  ∀ u : Waves ν, IntegrableOn (fun z => ‖u (g z)‖^2) B μ ∧
    (∫ z in B, ‖u (g z)‖^2 ∂μ) ≤ C*‖u‖^2

namespace ControlledChart
variable (L : ControlledChart ν μ B g C)

include L in
theorem mem (u : Waves ν) : MemLp (B.indicator (u ∘ g)) 2 μ := by
  apply (memLp_indicator_iff_restrict L.1).mpr
  exact (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable u).measurable.comp L.2.1).aestronglyMeasurable)).mpr (L.2.2.2.2 u).1

def act (L : ControlledChart ν μ B g C) (u : Waves ν) : Waves μ :=
  (L.mem u).toLp _

theorem act_ae (u : Waves ν) : ⇑(L.act u) =ᵐ[μ] B.indicator (u ∘ g) :=
  MemLp.coeFn_toLp _

theorem add (u v : Waves ν) : L.act (u+v) = L.act u + L.act v := by
  apply Lp.ext
  have he := L.2.2.2.1 _ _ (Lp.stronglyMeasurable (u+v)).measurable
    ((Lp.stronglyMeasurable u).measurable.add (Lp.stronglyMeasurable v).measurable)
    (Lp.coeFn_add u v)
  filter_upwards [he,L.act_ae (u+v),L.act_ae u,L.act_ae v,
    Lp.coeFn_add (L.act u) (L.act v)] with z hz ha hb hc hd
  rw [ha,hd,Pi.add_apply,hb,hc]
  by_cases h : z ∈ B
  · simpa [h] using hz h
  simp [h]

theorem mul (c : ℂ) (u : Waves ν) : L.act (c • u) = c • L.act u := by
  apply Lp.ext
  have he := L.2.2.2.1 _ _ (Lp.stronglyMeasurable (c • u)).measurable
    (measurable_const.smul (Lp.stronglyMeasurable u).measurable) (Lp.coeFn_smul c u)
  filter_upwards [he,L.act_ae (c • u),L.act_ae u,
    Lp.coeFn_smul c (L.act u)] with z hz ha hb hc
  rw [ha,hc,Pi.smul_apply,hb]
  by_cases h : z ∈ B
  · simpa [h] using hz h
  simp [h]

theorem bound (u : Waves ν) : ‖L.act u‖ ≤ Real.sqrt C * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt L.2.2.1,energy]
  refine Eq.trans_le ?_ (L.2.2.2.2 u).2
  rw [← integral_indicator L.1]
  apply integral_congr_ae
  filter_upwards [L.act_ae u] with z hz
  by_cases h : z ∈ B <;> simp [hz,h]

def operator (L : ControlledChart ν μ B g C) : Waves ν →L[ℂ] Waves μ :=
  LinearMap.mkContinuous
    ({ toFun := L.act, map_add' := L.add, map_smul' := L.mul } : Waves ν →ₗ[ℂ] Waves μ)
    (Real.sqrt C) L.bound

theorem formula (u : Waves ν) : ⇑(L.operator u) =ᵐ[μ] B.indicator (u ∘ g) :=
  L.act_ae u

end ControlledChart
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
