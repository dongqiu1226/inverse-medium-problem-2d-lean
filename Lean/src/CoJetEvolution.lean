import CoHalfDegree
import CoTimeCoefficients

/-! Lemma 5.9. Coordinatewise finite Picard iteration for the formal phase flow.
The zeroth coefficient is fixed and is not part of the array. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair


variable {I : Type*}

def decreasesWeight (w : I → ℕ) (F : State I → State I) :=
  ∀ i, Weighted w (w i) (fun x ↦ F x i)

def stage (F : State I → State I) : ℕ → ℝ → State I → State I
  | 0 => fun _ x ↦ x
  | n+1 => fun t x i ↦ x i + ∫ s in (0:ℝ)..t, F (stage F n s x) i

def evolve (w : I → ℕ) (F : State I → State I) (t : ℝ) (x : State I) : State I :=
  fun i ↦ stage F (w i+1) t x i

variable {w : I → ℕ} {F : State I → State I}

theorem stage_timed (hf : decreasesWeight w F) (n : ℕ) :
    ∀ i, Timed w (w i+1) (fun t x ↦ stage F n t x i) := by
  induction n with
  | zero => exact fun i ↦ Timed.fixed (Weighted.coord (w:=w) i)
  | succ n ih =>
    intro i
    have he := ((hf i).timed_subst (Y:=stage F n) ih).integrate
    exact (Timed.fixed (Weighted.coord (w:=w) i)).add (he.weaken (Nat.le_succ _))

theorem evolve_timed (hf : decreasesWeight w F) (i : I) :
    Timed w (w i+1) (fun t x ↦ evolve w F t x i) :=
  stage_timed hf (w i+1) i

theorem stage_stable (hf : decreasesWeight w F) (n : ℕ) :
    ∀ k ≥ n, ∀ i, w i < n → ∀ t x, stage F k t x i = stage F n t x i := by
  induction n with
  | zero => intro k _ i hi; omega
  | succ n ih =>
    rintro (_|k) hk i hi t x
    · omega
    simp only [stage]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    exact (hf i).locality (x:=stage F k s x) (y:=stage F n s x)
      (fun j hj ↦ ih k (by omega) j (by omega) s x)

theorem evolve_rhs (hf : decreasesWeight w F) (x : State I) (i : I) :
    Continuous (fun t ↦ F (evolve w F t x) i) :=
  ((hf i).timed_subst (Y:=evolve w F) (evolve_timed hf)).cont x

theorem evolve_eq (hf : decreasesWeight w F) (t : ℝ) (x : State I) (i : I) :
    evolve w F t x i = x i + ∫ s in (0:ℝ)..t, F (evolve w F s x) i := by
  change stage F (w i+1) t x i = _
  simp only [stage]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact (hf i).locality (x:=stage F (w i) s x) (y:=evolve w F s x)
    (fun j hj ↦ stage_stable hf (w j+1) (w i) hj j (Nat.lt_succ_self _) s x)

theorem evolve_triangular (hf : decreasesWeight w F) (t : ℝ) :
    triangular w (evolve w F t) := by
  intro i
  have he : (fun x ↦ evolve w F t x i - x i) =
      primitive (fun s x ↦ F (evolve w F s x) i) t := by
    funext x
    rw [evolve_eq hf t x i,add_sub_cancel_left]
    rfl
  rw [he]
  exact ((hf i).timed_subst (Y:=evolve w F) (evolve_timed hf)).integrate.atTime t

#print axioms stage_timed
#print axioms evolve_timed
#print axioms stage_stable
#print axioms evolve_rhs
#print axioms evolve_eq
#print axioms evolve_triangular
end Helmholtz.Concentration.MetricPair
end
