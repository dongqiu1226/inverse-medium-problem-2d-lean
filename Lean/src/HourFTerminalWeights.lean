import HourFTerminalChirp

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.P1S4Actual (Pure fixedOp lift)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_zero cutoff_mult)
open Helmholtz.Interfaces (Pair Smoothing LimitUniqueness Trajectory)
open Helmholtz.ShortSymbol (Symbol)


variable {W : Op} {u : Signal} {S R A h : ℝ}

theorem square_weight (hw : spatial (decayWeight 1) W) :
    spatial (fun x => (1+‖x‖^2)⁻¹) (W.comp W) := by
  apply spatial_comp hw hw
  intro x
  rw [decayWeight,Real.rpow_neg_one,← mul_inv,← sq,spatialBracket,Real.sq_sqrt (by positivity)]

theorem compact_weight (hw : spatial (decayWeight 1) W)
    (hu : ∀ᵐ y : Plane, R < ‖y‖ → u y = 0) :
    ∃ v : Signal, ‖v‖ ≤ (1+R^2)*‖u‖ ∧ u = W (W v) := by
  let a := fun y : Plane => min (1+R^2) (1+‖y‖^2)
  have ha : Measurable a := by unfold a; fun_prop
  have hb (y : Plane) : |a y| ≤ 1+R^2 := by
    rw [abs_of_nonneg (show 0 ≤ a y by unfold a; positivity)]
    exact min_le_left _ _
  obtain ⟨M,hM,hm⟩ := spatial_map ha (by positivity) hb
  refine ⟨M u,(M.le_opNorm u).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)),?_⟩
  apply Lp.ext
  filter_upwards [square_weight hw (M u),hm u,hu] with y hy hy' hz
  rw [comp_apply] at hy
  rw [hy,hy']
  rcases lt_or_ge R ‖y‖ with h|h
  · rw [hz h,mul_zero,mul_zero]
  have he : a y = 1+‖y‖^2 := min_eq_right
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h 2))
  rw [he,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity),
    Complex.ofReal_one,one_mul]

theorem compact_dual (hw : spatial (decayWeight 1) W)
    (hu : ∀ᵐ y : Plane, R < ‖y‖ → u y = 0) (g : Signal) :
    ‖inner ℂ u g‖ ≤ (1+R^2)*‖u‖*‖W (W g)‖ := by
  obtain ⟨v,hv,he⟩ := compact_weight hw hu
  have he' : inner ℂ u g = inner ℂ v (W (W g)) := by
    rw [he,spatial_symmetric hw,spatial_symmetric hw]
  rw [he']
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

theorem weighted_lift (hw : spatial (decayWeight 1) W) (hA : 0 ≤ A)
    (hu : ∀ g : Signal, ‖inner ℂ u g‖ ≤ A * ‖W (W g)‖) :
    ∃ v : Signal, ‖v‖^2 ≤ ‖u‖*A ∧ u = W v := by
  obtain ⟨v,hv,he⟩ := weighted_range (square_weight hw) hA hu
  refine ⟨W v,?_,he⟩
  have ht : inner ℂ (W v) (W v) = inner ℂ u v := by
    rw [he,comp_apply,spatial_symmetric hw (W v) v]
  have hself : ‖inner ℂ (W v) (W v)‖ = ‖W v‖^2 := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [← hself,ht]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

theorem weighted_rapid (hw : spatial (decayWeight 1) W) {B : ℝ}
    (hh : 0 < h) (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) (f : Signal)
    (hn : ‖u‖ ≤ B*h^(2*N+4)*‖f‖)
    (hu : ∀ g : Signal, ‖inner ℂ u g‖ ≤ A/h^4*‖f‖*‖W (W g)‖) :
    ∃ v : Signal, ‖v‖ ≤ (1+A+B)*h^N*‖f‖ ∧ u = W v := by
  obtain ⟨v,hv,he⟩ := weighted_lift hw (by positivity : 0 ≤ A/h^4*‖f‖) hu
  refine ⟨v,le_of_sq_le_sq (hv.trans ?_) (by positivity),he⟩
  calc
    _ ≤ B*h^(2*N+4)*‖f‖*(A/h^4*‖f‖) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (A*B)*(h^N*‖f‖)^2 := by
      rw [pow_add,mul_comm 2 N,pow_mul]
      field_simp <;> ring
    _ ≤ (1+A+B)^2 * (h^N*‖f‖)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA hB]) (sq_nonneg _)
    _ = _ := by ring

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end
