import CnFarTrace

/-!
Lemma 2.3, lines 530–546. Evaluate the exterior angular expansion on the boundary by continuity. The classical input concerns a single outgoing solution of a free equation on an arbitrary exterior disk, without a far-field bound.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


def Exterior (k R : ℝ) (v : Field) :=
  ContDiff ℝ 2 v ∧ Sommerfeld k v ∧
    ∀ x : Plane, R < ‖x‖ → laplace v x + (k:ℂ)^2*v x = 0

def ExteriorModes (H : Profile) : Prop :=
  ∀ k R : ℝ, 0 < k → 0 < R → ∀ v : Field, Exterior k R v →
    ∀ j : ℤ, ∃ c : ℂ, ∀ r : ℝ, R < r →
      raw (sectionAt v r) j = H j.natAbs (k*r)*c

variable {H : Profile} {k R : ℝ} {v : Field}

theorem raw_radius (hv : Continuous v) (j : ℤ) :
    Continuous (fun r ↦ raw (sectionAt v r) j) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  let W := fun p : ℝ × ℝ ↦ sectionAt v p.1 p.2
  let S := Icc (r-1) (r+1) ×ˢ Icc (0:ℝ) (2*π)
  have hc : Continuous W :=
    hv.comp (continuous_fst.smul (axis_smooth.continuous.comp continuous_snd))
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,_,hp⟩ := hs.exists_isMaxOn
    ⟨(r,0),⟨by linarith,by linarith⟩,⟨le_rfl,by positivity⟩⟩ hc.norm.continuousOn
  have he : ∀ᶠ u in 𝓝 r, ∀ᵐ θ ∂ν, ‖sectionAt v u θ*conj (phase j θ)‖ ≤ ‖W p‖ := by
    filter_upwards [Icc_mem_nhds (by linarith : r-1 < r) (by linarith : r < r+1)] with u hu
    unfold ν
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [raw_norm]
    exact hp (show (u,θ) ∈ S from ⟨hu,Ioc_subset_Icc_self hθ⟩)
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖W p‖)
    (Eventually.of_forall fun u ↦ (raw_integrable (section_cont hv u) j).aestronglyMeasurable)
    he (compact_arc continuous_const) (Eventually.of_forall fun θ ↦
      ((hv.comp (continuous_id.smul (show Continuous (fun _ : ℝ ↦ axis θ) from continuous_const))).tendsto r).mul_const _)

theorem closed_modes (h : ExteriorModes H) (d : Relations H)
    (hk : 0 < k) (hR : 0 < R) (hv : Exterior k R v) (j : ℤ) :
    ∃ c : ℂ, ∀ r : ℝ, R ≤ r → raw (sectionAt v r) j = H j.natAbs (k*r)*c := by
  obtain ⟨c,hc⟩ := h k R hk hR v hv j
  refine ⟨c,?_⟩
  intro r hr
  rcases hr.eq_or_lt with he|he
  · subst r
    have h₁ : ContinuousAt (H j.natAbs) (k*R) :=
      (profile_continuous d _).continuousAt (Ioi_mem_nhds (mul_pos hk hR))
    have h₂ : ContinuousAt (fun s ↦ H j.natAbs (k*s)*c) R :=
      (h₁.comp (continuousAt_const.mul continuousAt_id)).mul continuousAt_const
    have h₃ : (fun s ↦ raw (sectionAt v s) j) =ᶠ[𝓝[>] R]
        (fun s ↦ H j.natAbs (k*s)*c) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hc s hs
    exact tendsto_nhds_unique
      ((((raw_radius hv.1.continuous j).tendsto R).mono_left nhdsWithin_le_nhds).congr' h₃)
      (h₂.tendsto.mono_left nhdsWithin_le_nhds)
  · exact hc r he

#print axioms raw_radius
#print axioms closed_modes

end Helmholtz.Direct.Comparison
end
