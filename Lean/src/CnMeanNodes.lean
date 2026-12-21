import CnSubintervals

/-!
Proposition 3.3, lines 706–708. Integrability of the measured error is
sufficient. No continuity of the error or positivity of its average is
assumed. The case of zero integral is included in the same argument.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


theorem length_const {a b : ℝ} (hab : a ≤ b) (C : ℝ) :
    (∫ _x in Icc a b, C) = (b-a)*C := by
  rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal
    (sub_nonneg.mpr hab),smul_eq_mul]

variable {e : ℝ → ℝ} {a b C α K : ℝ} {N j : ℕ}

theorem cell_sample (hab : a < b) (hi : IntegrableOn e (Icc a b))
    (hb : (∫ x in Icc a b, e x) ≤ (b-a)*C) :
    ∃ x ∈ Icc a b, e x ≤ C := by
  by_contra! he
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have hc : Integrable (fun _ ↦ C) μ :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
  have hi' : Integrable e μ := hi
  have hd : Integrable (fun x ↦ e x-C) μ := hi'.sub hc
  have hp : 0 ≤ᵐ[μ] (fun x ↦ e x-C) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.mpr (he x hx).le
  have hz : (∫ x, e x-C ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hp)
    rw [integral_sub hi' hc]
    apply sub_nonpos.mpr
    exact hb.trans_eq (length_const hab.le C).symm
  have h₀ := (integral_eq_zero_iff_of_nonneg_ae hp hd).mp hz
  have h₁ : (fun _ : ℝ ↦ (1:ℝ)) =ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [h₀,ae_restrict_mem measurableSet_Icc] with x hx hx'
    exact False.elim ((he x hx').ne (sub_eq_zero.mp hx).symm)
  have ht := integral_congr_ae h₁
  unfold μ at ht
  rw [length_const hab.le,mul_one,integral_zero] at ht
  exact (sub_pos.mpr hab).ne' ht

theorem mean_nonneg (hα : α < 1) (hK : 0 < K) (he : ∀ x, 0 ≤ e x) :
    0 ≤ mean e α K := div_nonneg (integral_nonneg he) (band_length hα hK).le

theorem mean_sample (hα : α < 1) (hK : 0 < K) (he : ∀ x, 0 ≤ e x)
    (hi : IntegrableOn e (Icc (α*K) K)) (hj : j ≤ N) :
    ∃ x ∈ cell α K N j, e x ≤ 2*((N:ℝ)+1)*mean e α K := by
  have hs := cell_in hα hK hj
  have hh := width_pos hα hK N
  have ht : start α K N j < stop α K N j := lt_add_of_pos_right _ hh
  apply cell_sample ht (hi.mono_set hs)
  have h₀ : (∫ x in cell α K N j, e x) ≤ ∫ x in Icc (α*K) K, e x :=
    setIntegral_mono_set hi (Eventually.of_forall he) (Eventually.of_forall fun _ hx ↦ hs hx)
  apply h₀.trans_eq
  have ha := band_length hα hK
  rw [stop,add_sub_cancel_left,← mul_assoc,mul_comm _ (2*((N:ℝ)+1)),
    width_eq hα hK,mean,mul_div_cancel₀ _ ha.ne']

theorem nodes (hα : α < 1) (hK : 0 < K) (he : ∀ x, 0 ≤ e x)
    (hi : IntegrableOn e (Icc (α*K) K)) (N : ℕ) :
    ∃ X : ℕ → ℝ, (∀ j ≤ N, X j ∈ Icc (α*K) K) ∧
      (∀ j ≤ N, e (X j) ≤ 2*((N:ℝ)+1)*mean e α K) ∧
      ∀ i ≤ N, ∀ j ≤ N, i ≠ j → width α K N*(apart i j:ℝ) ≤ |X i-X j| := by
  have ha (j : ℕ) : ∃ x : ℝ, j ≤ N → x ∈ cell α K N j ∧
      e x ≤ 2*((N:ℝ)+1)*mean e α K := by
    by_cases hj : j ≤ N
    · obtain ⟨x,hx,hb⟩ := mean_sample hα hK he hi hj
      exact ⟨x,fun _ ↦ ⟨hx,hb⟩⟩
    · exact ⟨0,fun h ↦ (hj h).elim⟩
  choose X hX using ha
  exact ⟨X,fun j hj ↦ cell_in hα hK hj (hX j hj).1,fun j hj ↦ (hX j hj).2,
    fun i hi j hj hij ↦ gap hα hK hij (hX i hi).1 (hX j hj).1⟩

#print axioms length_const
#print axioms cell_sample
#print axioms mean_nonneg
#print axioms mean_sample
#print axioms nodes

end Helmholtz.Direct.Interpolation
end
