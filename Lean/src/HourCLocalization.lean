import HourCCone

/-!
Localization and polynomial order for one unmodulated operator.
The identity is not included among the localized generators. The
multiplication generator uses the actual wavefront theorem at N = 0
and the factor 1/2 from the two exponentials of a cosine.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.Strip
open RigidStrip (Optics Mesh scale medium Margin east north select east_eq)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J : ℕ} {M : Model ℂ} {A : Op ℂ LocalOp} {l m : ℕ}
    {T U : Operators J Directions X}

structure Localized (M : Model ℂ) (A : Op ℂ LocalOp)
    (l : ℕ) (T : Operators J Directions X) : Prop where
  bound : ∀ b v, Estimate b 0 v → Estimate (l+b) 0 (fun w => T w (v w))
  shade : ∀ w x, sourceCut (T w x) = T w x
  wave : ∀ b v, Estimate b 0 v → ∀ t : Track J, ∀ x : ℂ × ℂ, ‖x.1‖ ≤ 5/2 →
    x ∈ WF A t.h (fun i => T (t.pt i) (v (t.pt i))) →
    x.1 ∈ tsupport M.χ ∧ x ∈ WF A t.h (fun i => v (t.pt i))

theorem localized_zero (M : Model ℂ) (loc : Localization A) (l : ℕ) :
    Localized (J := J) M A l (fun _ => 0) := by
  refine ⟨fun _ _ _ => ⟨0,le_rfl,0,by simp⟩,by simp,?_⟩
  intro b v hv t x hd hx
  exact (zero_wf t.mesh.pos t.anti t.mesh.zero loc
    (show ‖x.1‖ < 4 by linarith) hx).elim

theorem Localized.add (ht : Localized M A l T) (hu : Localized M A l U) (loc : Localization A) :
    Localized M A l (fun w => T w + U w) := by
  refine ⟨fun b v hv => (ht.bound b v hv).add (hu.bound b v hv),?_,?_⟩
  · intro w x
    rw [LinearMap.add_apply,map_add,ht.shade,hu.shade]
  intro b v hv t x hd hx
  rcases wf_add_window t loc (ht.bound b v hv) (hu.bound b v hv)
    (show ‖x.1‖ < 4 by linarith) hx with h|h
  · exact ht.wave b v hv t x hd h
  exact hu.wave b v hv t x hd h

theorem Localized.sub (ht : Localized M A l T) (hu : Localized M A l U) (loc : Localization A) :
    Localized M A l (fun w => T w - U w) := by
  refine ⟨?_,?_,?_⟩
  · intro b v hv
    simpa only [LinearMap.sub_apply,sub_eq_add_neg,LinearMap.add_apply,LinearMap.neg_apply] using
      (ht.bound b v hv).add (hu.bound b v hv).neg
  · intro w x
    rw [LinearMap.sub_apply,map_sub,ht.shade,hu.shade]
  intro b v hv t x hd hx
  rcases wf_sub t.mesh.pos t.mesh.upper t.anti t.mesh.zero loc
    (t.moderate (ht.bound b v hv)) (t.moderate (hu.bound b v hv))
    (show ‖x.1‖ < 4 by linarith) hx with h|h
  · exact ht.wave b v hv t x hd h
  exact hu.wave b v hv t x hd h

theorem Localized.comp (ht : Localized M A l T) (hu : Localized M A m U) :
    Localized M A (l+m) (fun w => (T w).comp (U w)) := by
  refine ⟨?_,fun w x => ht.shade w (U w x),?_⟩
  · intro b v hv
    rw [Nat.add_assoc]
    exact ht.bound _ _ (hu.bound b v hv)
  intro b v hv t x hd hx
  have hh := ht.wave _ _ (hu.bound b v hv) t x hd hx
  exact ⟨hh.1,(hu.wave b v hv t x hd hh.2).2⟩

theorem half_apply (M : Model ℂ) (x : X) :
    multiply (halfEnvelope M) x = ((2:ℂ)⁻¹) • waveOp area coordinates M 0 x := by
  apply Lp.ext
  filter_upwards [multiply_apply (halfEnvelope M) x,
    Lp.coeFn_smul ((2:ℂ)⁻¹) (waveOp area coordinates M 0 x),
    pointwise_ae area (waveValue coordinates M 0) x] with z h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply]
  change _ = ((2:ℂ)⁻¹) * pointwise area (waveValue coordinates M 0) x z
  rw [h₃]
  simp only [halfEnvelope,envelope,waveValue,Q,ripple,ContinuousMap.coe_mk,
    zero_mul,Real.cos_zero,mul_one]
  ring

theorem wf_scalar {t : ℕ → ℝ} {v : ℕ → X} {x : ℂ × ℂ} (c : ℂ)
    (hx : x ∈ WF A t (fun i => c • v i)) : x ∈ WF A t v := by
  intro he
  apply hx
  obtain ⟨a,ha,hc,hp,h⟩ := he
  refine ⟨a,ha,hc,hp,?_⟩
  intro d
  obtain ⟨C,hC⟩ := h d
  refine ⟨‖c‖*C,hC.mono ?_⟩
  intro i hi
  dsimp only
  rw [map_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

theorem localized_base (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (loc : Localization A) :
    Localized (J := J) M A 0 (fun _ => multiply (halfEnvelope M)) := by
  refine ⟨?_,?_,?_⟩
  · intro b v hv
    obtain ⟨C,hC,h⟩ := hv
    rw [zero_add]
    refine ⟨‖pointwise area (halfEnvelope M)‖*C,by positivity,h.mono ?_⟩
    intro w hw
    rw [mul_assoc]
    exact ((pointwise area (halfEnvelope M)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  · intro w x
    rw [half_apply,map_smul,wave_shade M bg hb]
  intro b v hv t x hd hx
  simp only [half_apply] at hx
  have hh : Tendsto (fun i => t.h i * (0:ℝ)) atTop (𝓝 0) := by
    simp only [mul_zero]
    exact tendsto_const_nhds
  exact wave_front M t.mesh.pos t.anti t.mesh.zero (N := fun _ => 0) hh loc (t.moderate hv)
    (by linarith : ‖x.1‖ < 4) (wf_scalar _ hx)

#print axioms Localized.comp
#print axioms localized_base
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
