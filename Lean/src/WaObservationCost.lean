import WaSpectrum

/-! Lemma 3.1, lines 599–604. Keep the endpoint forcing in the supremum
norm. In the large-energy case B ≤ M/T, the cutoff source is O(M/T).
All constants depend only on the spatial gap and spectral bound. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {u v a p q : ℝ → X}

def commCost (κ : ℝ) := 26/Real.sqrt κ + 5

def timeSquare (κ C : ℝ) := 1260 * (2*C*(commCost κ)^2 + 8/κ)

def controlTime (κ C : ℝ) := 1 + Real.sqrt (timeSquare κ C)

theorem time_at_least_one (κ C : ℝ) : 1 ≤ controlTime κ C :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem time_large {C : ℝ} (hk : 0 < κ) (hc : 0 ≤ C) :
    timeSquare κ C < (controlTime κ C)^2 := by
  have h₀ : 0 ≤ timeSquare κ C := by unfold timeSquare; positivity
  unfold controlTime
  nlinarith [Real.sq_sqrt h₀,Real.sqrt_nonneg (timeSquare κ C)]

theorem commutator_bound (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    {M B t : ℝ} (ht : 1 ≤ T) (hm : 0 ≤ M) (hx : t ∈ Icc (-T) 0)
    (he : energy u v p t ≤ M^2) (hf : ‖a t + p t‖ ≤ B) (hb : B ≤ M/T) :
    ‖clipAcceleration T u v a t + clip T p t‖ ≤ commCost κ * (M/T) := by
  have hT : 0 < T := by linarith
  have hk := hG.pos
  have hs := Real.sqrt_pos.mpr hk
  obtain ⟨hw,hv,ha⟩ := bump_bounds hT hx
  have h₂ : 26/T^2 ≤ 26/T := by
    apply div_le_div_of_nonneg_left (by norm_num) hT
    nlinarith
  rw [clip_residual]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have h₁ := mul_le_mul (ha.trans h₂) (displacement_bound hG h hm he)
    (norm_nonneg _) (by positivity)
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 2 by norm_num))
    (speed_bound hG h hm he) (norm_nonneg _) (by positivity)
  have h₄ := (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hf.trans hb)
  refine (add_le_add (add_le_add h₁ h₃) h₄).trans_eq ?_
  unfold commCost
  ring

theorem commutator_energy (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    {M t : ℝ} (hT : 0 < T) (hm : 0 ≤ M) (hx : t ∈ Icc (-T) 0)
    (he : energy u v p t ≤ M^2) (h₀ : M^2/2 ≤ energy u v p t) :
    (M^2/2) * (bump T t)^2 ≤
      2*energy (clip T u) (clipVelocity T u v) (clip T p) t + (8/κ)*(M/T)^2 := by
  have hk := hG.pos
  have hs := Real.sqrt_pos.mpr hk
  have hi : 0 ≤ inner ℝ (u t) (p t) :=
    (mul_nonneg hk.le (sq_nonneg _)).trans (hG.gap (h.base t))
  have hl := mul_le_mul (bump_bounds hT hx).2.1 (displacement_bound hG h hm he)
    (norm_nonneg _) (by positivity)
  have hc := pow_le_pow_left₀ (by positivity) hl 2
  have ha : 2*(2/T * (M/Real.sqrt κ))^2 = (8/κ)*(M/T)^2 := by
    rw [mul_pow,div_pow,div_pow,Real.sq_sqrt hk.le]
    ring
  have hu := mul_le_mul_of_nonneg_left h₀ (sq_nonneg (bump T t))
  have hn := mul_nonneg (sq_nonneg (bump T t)) hi
  linarith [clip_energy u v p T t]

#print axioms time_at_least_one
#print axioms time_large
#print axioms commutator_bound
#print axioms commutator_energy
end Helmholtz.WaveWindow.Control
end
