import CoJetWeight

/-! Paper 3020–3026. Keep dependence on real flow time separate from weighted
polynomial dependence on the input jet. Expansion uses finite sums. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


variable {I : Type*} {w : I → ℕ}

inductive Timed (w : I → ℕ) (n : ℕ) : (ℝ → State I → ℂ) → Prop
  | product {a : ℝ → ℂ} {f : State I → ℂ} :
      Continuous a → Weighted w n f → Timed w n (fun t x ↦ a t * f x)
  | add {g h} : Timed w n g → Timed w n h → Timed w n (fun t x ↦ g t x + h t x)

variable {n m : ℕ} {f g : ℝ → State I → ℂ}

theorem Timed.fixed {a : State I → ℂ} (ha : Weighted w n a) :
    Timed w n (fun _ ↦ a) := by
  simpa using (Timed.product (a:=fun _ ↦ (1:ℂ)) continuous_const ha)

theorem Timed.cont (hf : Timed w n f) (x : State I) :
    Continuous (fun t ↦ f t x) := by
  induction hf with
  | product hc _ => exact hc.mul continuous_const
  | add _ _ hg hh => exact hg.add hh

theorem Timed.atTime (hf : Timed w n f) (t : ℝ) : Weighted w n (f t) := by
  induction hf with
  | @product a p _ hp =>
    exact ((Weighted.const (w:=w) (a t)).mul hp).weaken (by omega)
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem Timed.weaken (hf : Timed w n f) (hm : n ≤ m) : Timed w m f := by
  induction hf with
  | product hc hp => exact Timed.product hc (hp.weaken hm)
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem Timed.mul (hf : Timed w n f) (hg : Timed w m g) :
    Timed w (n+m) (fun t x ↦ f t x * g t x) := by
  induction hf with
  | @product a p ha hp =>
    induction hg with
    | @product b q hb hq =>
      simp_rw [show ∀ t x, a t * p x * (b t * q x) = (a t * b t) * (p x * q x) by
        intros; ring]
      exact Timed.product (ha.mul hb) (hp.mul hq)
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact h₁.add h₂
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂

def primitive (f : ℝ → State I → ℂ) (t : ℝ) (x : State I) :=
  ∫ s in (0:ℝ)..t, f s x

theorem Timed.integrate (hf : Timed w n f) : Timed w n (primitive f) := by
  induction hf with
  | @product a p ha hp =>
    have hc : Continuous (fun t ↦ ∫ s in (0:ℝ)..t, a s) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
          ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).continuousAt
    have he : primitive (fun t x ↦ a t * p x) =
        (fun t x ↦ (∫ s in (0:ℝ)..t, a s) * p x) := by
      funext t x
      simp only [primitive,intervalIntegral.integral_mul_const]
    rw [he]
    exact Timed.product hc hp
  | @add p q h₁ h₂ ih jh =>
    have he : primitive (fun t x ↦ p t x + q t x) =
        (fun t x ↦ primitive p t x + primitive q t x) := by
      funext t x
      exact intervalIntegral.integral_add ((h₁.cont x).intervalIntegrable 0 t)
        ((h₂.cont x).intervalIntegrable 0 t)
    rw [he]
    exact ih.add jh

theorem Weighted.timed_subst {a : State I → ℂ} (ha : Weighted w n a)
    {Y : ℝ → State I → State I}
    (hy : ∀ i, Timed w (w i+1) (fun t x ↦ Y t x i)) :
    Timed w n (fun t x ↦ a (Y t x)) := by
  induction ha with
  | const c => exact Timed.fixed (Weighted.const _)
  | coord i => exact hy i
  | weaken _ h ih => exact ih.weaken h
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

#print axioms Timed.fixed
#print axioms Timed.cont
#print axioms Timed.atTime
#print axioms Timed.weaken
#print axioms Timed.mul
#print axioms Timed.integrate
#print axioms Weighted.timed_subst
end Helmholtz.Concentration.MetricPair
end
