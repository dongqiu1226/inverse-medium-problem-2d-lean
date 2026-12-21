import WaWindow

/-! Lemma 3.1, lines 597–600. Compute the actual two commutator terms,
including the time factors. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {u v a p q : ℝ → X}

def clip (T : ℝ) (u : ℝ → X) (t : ℝ) := bump T t • u t

def clipVelocity (T : ℝ) (u v : ℝ → X) (t : ℝ) :=
  slope T t • u t + bump T t • v t

def clipAcceleration (T : ℝ) (u v a : ℝ → X) (t : ℝ) :=
  curve T t • u t + (2*slope T t) • v t + bump T t • a t

theorem Flight.der_clip (h : Flight G u v a p q) (T t : ℝ) :
    HasDerivAt (clip T u) (clipVelocity T u v t) t := by
  rw [clipVelocity, add_comm]
  exact (bump_deriv T t).smul (h.uDer t)

theorem Flight.der_speed (h : Flight G u v a p q) (T t : ℝ) :
    HasDerivAt (clipVelocity T u v) (clipAcceleration T u v a t) t := by
  have he := ((slope_deriv T t).smul (h.uDer t)).add ((bump_deriv T t).smul (h.vDer t))
  convert he using 1 <;> try rfl
  unfold clipAcceleration
  rw [two_mul,add_smul]
  abel

theorem Flight.continuous_clip (h : Flight G u v a p q) (T : ℝ) :
    Continuous (clip T u) ∧ Continuous (clipVelocity T u v) ∧
    Continuous (clipAcceleration T u v a) ∧ Continuous (clip T p) := by
  have hu := h.cont_u
  have hv := h.cont_v
  have hp := h.cont_p
  have ha := h.acc
  unfold clip clipVelocity clipAcceleration bump slope curve
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

theorem clip_endpoints (u v : ℝ → X) (ht : 0 < T) :
    clip T u (-T) = 0 ∧ clip T u 0 = 0 ∧
    clipVelocity T u v (-T) = 0 ∧ clipVelocity T u v 0 = 0 := by
  simp [clip,clipVelocity,(vanish_left ht).1,(vanish_left ht).2,
    (vanish_right T).1,(vanish_right T).2]

theorem clip_residual (u v a p : ℝ → X) (T t : ℝ) :
    clipAcceleration T u v a t + clip T p t =
      curve T t • u t + (2*slope T t) • v t + bump T t • (a t + p t) := by
  simp [clipAcceleration,clip,smul_add,add_assoc]

theorem clip_energy (u v p : ℝ → X) (T t : ℝ) :
    (bump T t)^2 * energy u v p t ≤
      2*energy (clip T u) (clipVelocity T u v) (clip T p) t +
        2*(|slope T t| * ‖u t‖)^2 +
          (-(bump T t)^2 * inner ℝ (u t) (p t)) := by
  have he : bump T t • v t = clipVelocity T u v t - slope T t • u t := by
    rw [clipVelocity,add_sub_cancel_left]
  have hle : |bump T t| * ‖v t‖ ≤ ‖clipVelocity T u v t‖ + |slope T t| * ‖u t‖ := by
    simpa only [← he,norm_smul,Real.norm_eq_abs] using
      norm_sub_le (clipVelocity T u v t) (slope T t • u t)
  have hs := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hle 2
  rw [mul_pow,sq_abs] at hs
  simp only [energy,clip,real_inner_smul_left,real_inner_smul_right]
  nlinarith [sq_nonneg (‖clipVelocity T u v t‖ - |slope T t| * ‖u t‖)]

#print axioms Flight.der_clip
#print axioms Flight.der_speed
#print axioms Flight.continuous_clip
#print axioms clip_endpoints
#print axioms clip_residual
#print axioms clip_energy
end Helmholtz.WaveWindow.Control
end
