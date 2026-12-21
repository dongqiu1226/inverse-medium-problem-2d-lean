import LocalPerturbation

/-!
TeX 2281–2285, 2304–2312. Differentiate the *undifferentiated* field and
observation identities on a genuine open interval about the background.
The radius is local to the fixed operators. No uniform expansion radius
in the oscillation index or the frequency is used.
-/
noncomputable section
open Set Filter
open scoped Topology

namespace Helmholtz.Instability.PatchChain
open FirstBorn FirstBorn.Local Original

variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem response_jet (T : FirstBorn.Op V) (L : V →L[ℝ] A)
    (v : ℝ → V) (S : ℝ → A) {O : Set ℝ} (ho : IsOpen O) (h₀ : (0:ℝ) ∈ O)
    (hf : ∀ t ∈ O, v t - v 0 = t • T (v t))
    (hs : ∀ t ∈ O, S t = S 0 + t • L (v t)) (d : ℕ) :
    iteratedDeriv (d+1) S 0 = ((d+1).factorial:ℝ) • L ((T^d) (v 0)) := by
  let Q := ContinuousLinearMap.id ℝ V
  let G := localG 0 T Q
  let U := window 0 T Q ∩ O
  have hu : IsOpen U := (window_open 0 T Q).inter ho
  have hz : (0:ℝ) ∈ U := ⟨center_mem 0 T Q,h₀⟩
  have hG : ∀ t ∈ U, ∀ u ∈ U, ∀ x,
      G u x - G t x = (u-t) • G t (Q (G u x)) :=
    fun t ht u hu' ↦ local_resolvent 0 T Q t ht.1 u hu'.1
  let w := total G Q 0 (v 0)
  have hw : w 0 = v 0 := by simp [w,total]
  have hb : G 0 = T := local_at_center 0 T Q
  obtain ⟨hA, hv⟩ := field_identities G Q 0 (v 0) hG
  have same : ∀ t ∈ U, v t = w t := by
    intro t ht
    have hi : w t - w 0 = (t-0) • G 0 (Q (w t)) := hv 0 hz t ht
    rw [hw,hb,sub_zero] at hi
    apply residual_injective ht.1
    change v t - (t-0) • T (Q (v t)) = w t - (t-0) • T (Q (w t))
    rw [sub_zero,← hi]
    change v t - t • T (v t) = _
    rw [← hf t ht.2]
    abel
  have hm : ∀ t ∈ U, S t = S 0 + t • L (w t) := by
    intro t ht
    rw [← same t ht,hs t ht.2]
  have h := measured_jet hu hA hv L S hm d hz
  rw [zero_smul,add_zero,iterate_eq,interaction,hb] at h
  have hw' : total G Q 0 (v 0) 0 = v 0 := hw
  rw [hw'] at h
  have he : T.comp Q = T := by ext x; rfl
  rw [he] at h
  exact h

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Real operator on complex-linear synthesis maps. -/
def actLeft (D : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D] (T : E →L[ℂ] F) :
    (D →L[ℂ] E) →L[ℝ] (D →L[ℂ] F) :=
  let L : (D →L[ℂ] E) →ₗ[ℝ] (D →L[ℂ] F) :=
    { toFun := fun B ↦ T.comp B
      map_add' := by intro B C; ext x; exact map_add T (B x) (C x)
      map_smul' := by intro c B; ext x; exact (T.restrictScalars ℝ).map_smul c (B x) }
  L.mkContinuous ‖T‖ (fun B ↦ T.opNorm_comp_le B)

theorem act_pow (T : E →L[ℂ] E) (B : D →L[ℂ] E) (d : ℕ) :
    ((actLeft D T)^d) B = (T^d).comp B := by
  induction d with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ d ih =>
    rw [pow_succ',pow_succ' T]
    change T.comp (((actLeft D T)^d) B) = _
    rw [ih]
    rfl

theorem operator_jet [CompleteSpace E] (T : E →L[ℂ] E) (L : E →L[ℂ] F)
    (U : ℝ → D →L[ℂ] E) (S : ℝ → D →L[ℂ] F)
    {O : Set ℝ} (ho : IsOpen O) (h₀ : (0:ℝ) ∈ O)
    (hf : ∀ t ∈ O, U t - U 0 = t • T.comp (U t))
    (hs : ∀ t ∈ O, S t = S 0 + t • L.comp (U t)) (d : ℕ) :
    iteratedDeriv (d+1) S 0 =
      ((d+1).factorial:ℝ) • L.comp ((T^d).comp (U 0)) := by
  have h := response_jet (actLeft D T) (actLeft D L) U S ho h₀ hf hs d
  rw [act_pow] at h
  exact h

#print axioms response_jet
#print axioms act_pow
#print axioms operator_jet

end Helmholtz.Instability.PatchChain
end
