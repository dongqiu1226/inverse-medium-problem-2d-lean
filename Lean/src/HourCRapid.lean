import HourCFields

/-!
Closure rules for rapidly decreasing errors on the real frequency
window. Only one finite seminorm is needed to transfer a residual
from the chart to a norm on the space of physical fields.
-/
noncomputable section
namespace Helmholtz.Instability.RealWindow
open P1Off

variable {J : ℕ} {Y : Type} {X : Type*} [NormedAddCommGroup X] {l m s : ℕ}
  {v u : Point J Y → X}

theorem Rapid.congr (h : Rapid v) (he : Large (fun w => v w = u w)) : Rapid u :=
  fun s => (h s).congr he

theorem Rapid.neg (h : Rapid v) : Rapid (fun w => -v w) := fun s => (h s).neg

theorem Rapid.add (hu : Rapid u) (hv : Rapid v) : Rapid (fun w => u w + v w) :=
  fun s => (hu s).add (hv s)

theorem Rapid.sub (hu : Rapid u) (hv : Rapid v) : Rapid (fun w => u w - v w) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem Rapid.dominated (hu : Rapid u) (hv : ∀ w, ‖v w‖ ≤ ‖u w‖) : Rapid v := by
  intro s
  obtain ⟨C,hC,h⟩ := hu s
  exact ⟨C,hC,h.mono (fun w hw => (hv w).trans hw)⟩

variable [NormedSpace ℝ X]

theorem Rapid.const (h : Rapid u) (r : ℝ) : Rapid (fun w => r • u w) := by
  intro s
  obtain ⟨C,hC,h⟩ := h s
  refine ⟨|r| * C,by positivity,h.mono ?_⟩
  intro w hw
  rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)

theorem Rapid.unscale (h : Rapid u) : Rapid (fun w => w.μ⁻¹ • u w) := by
  intro s
  obtain ⟨C,hC,h⟩ := h (s+J)
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw
  have := w.pos
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w.shift.1)]
  refine (mul_le_mul w.shift.2.2.1 hw (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold weight
  rw [pow_add]
  field_simp

variable {S I : Type*} [AddCommGroup S] [Module ℝ S] {p : OffAxis.Jets S I}

abbrev Quantization (J : ℕ) (Y : Type) (X S : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup S] [Module ℝ S] := Point J Y → S →ₗ[ℝ] Op X

def KernelBound (p : OffAxis.Jets S I) (d : ℕ) (Q : Quantization J Y X S) : Prop :=
  ∃ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ Large fun w =>
    ∀ f : S, ∀ r : ℝ, 0 ≤ r →
    (∀ i, p.tier i ≤ t → ∀ j ≤ t, ‖p.value i j f‖ ≤ r) →
    ∀ x, ‖Q w f x‖ ≤ C*w.N^d*r*‖x‖

theorem transfer {Q : Quantization J Y X S} {d : ℕ} {f : Point J Y → S}
    (hQ : KernelBound p d Q) (hf : Size p l s f) (hv : Estimate m 0 v) :
    Estimate (l+m+d) s (fun w => Q w (f w) (v w)) := by
  obtain ⟨t,C,hC,h⟩ := hQ
  obtain ⟨B,hB,hf⟩ := hf t
  obtain ⟨A,hA,hv⟩ := hv
  refine ⟨C*B*A,by positivity,(h.and (hf.and hv)).mono ?_⟩
  intro w hw
  have hn := w.pos
  have hb := mul_nonneg hB (weight_pos l s w).le
  refine (hw.1 _ _ hb hw.2.1 _).trans ?_
  refine (mul_le_mul_of_nonneg_left hw.2.2
    (mul_nonneg (mul_nonneg hC (pow_nonneg hn.le _)) hb)).trans_eq ?_
  simp only [weight,pow_zero,div_one,pow_add]
  ring

theorem Estimate.dominated (h : Estimate l s v) (hu : ∀ w, ‖u w‖ ≤ ‖v w‖) :
    Estimate l s u := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.mono (fun w hw => (hu w).trans hw)⟩

theorem Size.tame {U : Step J Y S}
    (h : ∀ t : ℕ, ∃ b : ℕ, ∃ C : ℝ, 0 ≤ C ∧ Large fun w =>
      ∀ f : S, ∀ r : ℝ, 0 ≤ r →
      (∀ i, p.tier i ≤ b → ∀ j ≤ b, ‖p.value i j f‖ ≤ r) →
      ∀ i, p.tier i ≤ t → ∀ j ≤ t, ‖p.value i j (U w f)‖ ≤ C*r) :
    StableStep p U := by
  intro l s f hf t
  obtain ⟨b,C,hC,h⟩ := h t
  obtain ⟨D,hD,k⟩ := hf b
  refine ⟨C*D,by positivity,(h.and k).mono ?_⟩
  intro w hw i hi j hj
  rw [mul_assoc]
  exact hw.1 _ _ (mul_nonneg hD (weight_pos l s w).le) hw.2 i hi j hj

#print axioms Rapid.unscale
#print axioms transfer
#print axioms Size.tame
end Helmholtz.Instability.RealWindow
end
