import SphereInverse
/-! Convert rapid harmonic tails into a bounded smoothing operator
after a right derivative. No graph extension is supplied as an input. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S : SphereChart E} {k : ℕ → ℝ} {Ψ : MicrolocalClass E}
set_option maxHeartbeats 2400000

/-- The order-three gain on each harmonic subspace is a consequence
of the classical residual kernel estimate, with no reference to a shift. -/
def DegreeDecay (S : SphereChart E) (k : ℕ → ℝ) (R : Family E) :=
  ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j : ℕ, ∀ x ∈ S.D j,
    ‖R n x‖ ≤ C * scale k n ^ r * (1 / ((j:ℝ)+1)^3) * ‖x‖

omit [CompleteSpace E] in
private theorem degree_projection (d : Resolution S) (i : ℕ) :
    ∃ L : E →L[ℂ] E, ‖L‖ ≤ 1 ∧ (∀ x, L x ∈ S.D i) ∧
      ∀ j, ∀ x ∈ S.D j, L x = if i = j then x else 0 := by
  let c := fun j : ℕ => if i = j then (1:ℂ) else 0
  obtain ⟨L,hL,he,_⟩ := d.diagonal c 1 zero_le_one (by intro j; unfold c; split <;> simp)
  have hact (j) (x : E) (hx : x ∈ S.D j) : L x = if i = j then x else 0 := by
    rw [he j x hx]
    unfold c
    split <;> simp
  refine ⟨L,hL,?_,hact⟩
  intro x
  have h := L.hasSum (d.synthesis x)
  have hx : L x = d.mode i x := by
    apply h.unique
    convert! hasSum_ite_eq i (d.mode i x) using 1
    funext j
    rw [hact j _ (d.degree j x)]
    split
    · subst j; simp
    next hne => simp [Ne.symm hne]
  rw [hx]
  exact d.degree _ _

private def weight (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)^2
private theorem weight_sum : Summable weight := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  convert! h using 1
  funext j
  rw [weight,Real.rpow_two,sq_abs]

theorem DegreeDecay.derivative (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    {R : Family E} (h : DegreeDecay S k R) :
    ∃ Z : Family E, Negligible (scale k) Z ∧
      ∀ n j, ∀ x ∈ S.D j, Z n x = eigen j • R n x := by
  choose P hp hmem hact using degree_projection d
  let F := fun n j => eigen j • (R n).comp (P j)
  have bounds (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n j : ℕ,
      ‖F n j‖ ≤ C * scale k n ^ r * weight j := by
    obtain ⟨C,hC,hr⟩ := h r
    refine ⟨C,hC,?_⟩
    intro n j
    have ht : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
    have hj : 0 < (j:ℝ)+1 := by positivity
    have hj' : ‖eigen j‖ ≤ (j:ℝ)+1 := by
      rw [eigen,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      linarith
    have hR : ‖(R n).comp (P j)‖ ≤ C * scale k n ^ r * (1/((j:ℝ)+1)^3) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      exact (hr n j _ (hmem j x)).trans (mul_le_mul_of_nonneg_left
        (((P j).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hp j))) (by positivity))
    rw [show F n j = eigen j • (R n).comp (P j) from rfl,norm_smul]
    refine (mul_le_mul hj' hR (norm_nonneg _) hj.le).trans_eq ?_
    unfold weight
    field_simp
  have summ (n) : Summable (F n) := by
    obtain ⟨C,_,hc⟩ := bounds 0
    exact Summable.of_norm_bounded (weight_sum.mul_left (C * scale k n ^ 0)) (hc n)
  refine ⟨fun n => ∑' j, F n j,?_,?_⟩
  · intro r
    obtain ⟨C,_,hc⟩ := bounds r
    refine ⟨C * ∑' j, weight j,Eventually.of_forall fun n => ?_⟩
    exact (tsum_of_norm_bounded (weight_sum.hasSum.mul_left (C * scale k n ^ r))
      (hc n)).trans_eq (by ring)
  intro n j x hx
  have hsum := (ContinuousLinearMap.apply ℂ E x).hasSum (summ n).hasSum
  apply hsum.unique
  convert! hasSum_ite_eq j (eigen j • R n x) using 1
  funext i
  change eigen i • R n (P i x) = _
  rw [hact i j x hx]
  by_cases h : i = j
  · subst i; simp
  simp [h]

theorem separated_from_degree (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (h : ∀ Q B, Ψ.admissible Q → Ψ.admissible B → Ψ.support Q ⊆ Ψ.core B →
      DegreeDecay S k (restricted Q B)) : SeparatedDerivative S k Ψ :=
  fun Q B hQ hB hs => (h Q B hQ hB hs).derivative d hk

#print axioms separated_from_degree
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
