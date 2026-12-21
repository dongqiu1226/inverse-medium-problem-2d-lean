import ProfileIncidence

/- Lemma 5.9. The slope-intercept chart omits vertical chords. In arc
length coordinates on a circle there are at most two vertical partners
for each fixed endpoint, including the diagonal. Both orders are covered. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

def foldedAngle (x : ℝ) := min x (2*Real.pi-x)

theorem folded_cos {x : ℝ} (hx : x ∈ Icc 0 (2*Real.pi)) :
    foldedAngle x ∈ Icc 0 Real.pi ∧ Real.cos (foldedAngle x) = Real.cos x := by
  obtain ⟨ha,hb⟩ := hx
  rcases le_total x (2*Real.pi-x) with h | h
  · rw [foldedAngle,min_eq_left h]
    exact ⟨⟨ha,by linarith⟩,rfl⟩
  rw [foldedAngle,min_eq_right h]
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,one_mul,zero_mul,add_zero]

theorem vertical_angles {x y : ℝ} (hx : x ∈ Icc 0 (2*Real.pi))
    (hy : y ∈ Icc 0 (2*Real.pi)) (he : Real.cos x = Real.cos y) :
    y = x ∨ y = 2*Real.pi-x := by
  obtain ⟨hx',ht⟩ := folded_cos hx
  obtain ⟨hy',hu⟩ := folded_cos hy
  have eq := Real.strictAntiOn_cos.injOn hx' hy' (ht.trans (he.trans hu.symm))
  unfold foldedAngle at eq
  rcases le_total x (2*Real.pi-x) with h | h
  · rw [min_eq_left h] at eq
    rcases le_total y (2*Real.pi-y) with k | k
    · rw [min_eq_left k] at eq
      exact Or.inl eq.symm
    rw [min_eq_right k] at eq
    exact Or.inr (by linarith)
  rw [min_eq_right h] at eq
  rcases le_total y (2*Real.pi-y) with k | k
  · rw [min_eq_left k] at eq
    exact Or.inr eq.symm
  rw [min_eq_right k] at eq
  exact Or.inl (by linarith)

/-- Arc length parameters are used directly, with the radius retained. -/
def verticalPairs (R : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1/R ∈ Icc 0 (2*Real.pi) ∧ z.2/R ∈ Icc 0 (2*Real.pi) ∧
    R * Real.cos (z.1/R) = R * Real.cos (z.2/R)}

theorem vertical_fiber {R : ℝ} (hR : 0 < R) (x : ℝ) :
    (Prod.mk x) ⁻¹' verticalPairs R ⊆ ({x,2*Real.pi*R-x} : Set ℝ) := by
  intro y hy
  change x/R ∈ Icc 0 (2*Real.pi) ∧ y/R ∈ Icc 0 (2*Real.pi) ∧
    R * Real.cos (x/R) = R * Real.cos (y/R) at hy
  rcases vertical_angles hy.1 hy.2.1 (mul_left_cancel₀ hR.ne' hy.2.2) with he | he
  · have eq : y = x := by
      have hn := hR.ne'
      field_simp at he
      exact he
    simp [eq]
  · have hn := hR.ne'
    field_simp at he
    have eq : y = 2*Real.pi*R-x := by linarith
    simp [eq]

theorem vertical_null {R : ℝ} (hR : 0 < R) : volume (verticalPairs R) = 0 := by
  have hm : MeasurableSet (verticalPairs R) := by
    unfold verticalPairs
    exact (isClosed_Icc.preimage (show Continuous (fun z : ℝ × ℝ => z.1/R) by fun_prop)).measurableSet.inter
      ((isClosed_Icc.preimage (show Continuous (fun z : ℝ × ℝ => z.2/R) by fun_prop)).measurableSet.inter
        (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet)
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he (x : ℝ) : volume ((Prod.mk x) ⁻¹' verticalPairs R) = 0 := by
    apply measure_mono_null (vertical_fiber hR x)
    exact ((Set.finite_singleton (2*Real.pi*R-x)).insert x).countable.measure_zero (volume : Measure ℝ)
  simp [he]

#print axioms folded_cos
#print axioms vertical_angles
#print axioms vertical_fiber
#print axioms vertical_null
end Helmholtz.Concentration.Lines
end
