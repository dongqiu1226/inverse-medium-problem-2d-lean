import P1S5Dual
import Helmholtz.P1S5RieszState

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
The first radial moment of the Riesz coordinate gives a genuine
supported real L² sample. Support is checked after inversion via
density of the exterior tests, including imaginary tests.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Set MeasureTheory Filter Real
open scoped Topology
set_option maxHeartbeats 1000000

def lower : Factor where
  symbol := fun ξ => √‖ξ‖ / weight ξ
  measurable := continuous_norm.sqrt.measurable.div weight_continuous.measurable
  bound := by
    intro ξ
    have h := weight_one ξ
    have hp := zero_lt_one.trans_le h
    rw [abs_of_nonneg (div_nonneg (sqrt_nonneg _) hp.le),div_le_one hp,sqrt_le_iff]
    exact ⟨hp.le,(weight_large ξ).trans (le_self_pow₀ h (by decide))⟩

theorem lower_eq {U W : State} (hu : Raised U W) : lower.op U = low.op W := by
  apply Lp.ext
  filter_upwards [lower.op_ae U,low.op_ae W,hu] with ξ hl hw he
  rw [hl,hw,he]
  change (√‖ξ‖ / weight ξ) • U ξ = (weight ξ)⁻¹ • √‖ξ‖ • U ξ
  rw [div_eq_inv_mul,mul_smul]

theorem raise_spectral {v : Contrast} {u : State} (hu : Spectral v u) : Raised u (freq v) := by
  have hn : ∀ᵐ ξ ∂(volume : Measure Plane), ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [hu,hn] with ξ h hξ
  rw [h,smul_inv_smul₀ (sqrt_pos.mpr (norm_pos_iff.mpr hξ)).ne']

theorem raised_physical {v : Contrast} {u : State} (hu : Raised u (freq v)) :
    Spectral v u := by
  have hn : ∀ᵐ ξ ∂(volume : Measure Plane), ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [hu,hn] with ξ h hξ
  rw [h,inv_smul_smul₀ (sqrt_pos.mpr (norm_pos_iff.mpr hξ)).ne']

theorem supported_recovery {w : ℕ → Contrast} {W : State}
    (hw : ∀ i, Supported (w i)) (ht : Tendsto (fun i => down (w i)) atTop (𝓝 (low.op W))) :
    ∃ v : Contrast, Supported v ∧ freq v = W := by
  have hclosed : IsClosed {k : State | inner ℝ W k = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hr : exteriorTests ⊆ {k : State | inner ℝ W k = 0} := by
    refine exterior_density.trans (closure_minimal ?_ hclosed)
    rintro _ ⟨hk,t,rfl⟩
    change inner ℝ W (low.op t) = 0
    rw [← low.symm]
    apply tendsto_nhds_unique (ht.inner (tendsto_const_nhds (x:=t)))
    exact (tendsto_const_nhds (x:=(0:ℝ))).congr (fun i => by
      rw [← low_freq,Factor.symm]; exact (hk _ (hw i)).symm)
  obtain ⟨v,hv,he⟩ := physical_projection W
  have h₁ : inner ℝ W (W-freq v) = 0 := hr he
  have h₂ : inner ℝ (freq v) (W-freq v) = 0 := he v hv
  have h₃ : W - freq v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,h₁,h₂,sub_self]
  exact ⟨v,hv,(sub_eq_zero.mp h₃).symm⟩

theorem spectral_recovery {w : ℕ → Contrast} {u : ℕ → State} {U : State}
    (hw : ∀ i, Supported (w i)) (hu : ∀ i, Spectral (w i) (u i))
    (ht : Tendsto u atTop (𝓝 U)) (hi : Integrable (power 1 U)) :
    ∃ v : Contrast, Supported v ∧ Spectral v U := by
  obtain ⟨W,hW⟩ := raised_exists hi
  have he (i : ℕ) : lower.op (u i) = down (w i) :=
    (lower_eq (raise_spectral (hu i))).trans (low_freq _)
  have hd := (lower.op.continuous.tendsto U).comp ht
  rw [lower_eq hW] at hd
  obtain ⟨v,hv,hf⟩ := supported_recovery hw (hd.congr he)
  exact ⟨v,hv,raised_physical (by rwa [hf])⟩

#print axioms lower_eq
#print axioms raise_spectral
#print axioms raised_physical
#print axioms supported_recovery
#print axioms spectral_recovery
end Helmholtz.P1S5Gain
end
