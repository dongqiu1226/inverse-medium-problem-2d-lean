import ScRowDilation
import CoSidesAB

/-!
Lemma 4.6, lines 795–796, 909–915 and 957–960. Uniform
bounds for the actual left quantization. The spatial diagonal
cutoff is used only through its continuity, size, and range.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial
open Helmholtz.Paper.SmoothRows


def complexPhaseSymbol (a : Phase → ℝ) (z : Phase) := (a z:ℂ)

variable {A : Mask} {κ : Helmholtz.Paper.SmoothRows.Kernel} {R D B h : ℝ}
variable {a : Phase → ℝ}

theorem complex_symbol_data (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a) :
    ContDiff ℝ ∞ (complexPhaseSymbol a) ∧ HasCompactSupport (complexPhaseSymbol a) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp ha,
    (show IsCompact (tsupport a) from hs).of_isClosed_subset isClosed_closure
      (closure_mono ?_)⟩
  intro z hz he
  exact hz (by simp [complexPhaseSymbol,show a z = 0 from he])

theorem left_formula (hh : 0 < h) (x y : Plane) :
    left h κ a x y = (κ x y / (((2*Real.pi*h)^2:ℝ):ℂ)) *
      inverseIntegral (symbolRow (complexPhaseSymbol a) x)
        ((2*Real.pi*h)⁻¹ • (x-y)) := by
  unfold left inverseIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  congr 1
  unfold phaseFactor posPhase
  rw [real_inner_smul_left]
  have he : 2*Real.pi*((2*Real.pi*h)⁻¹*inner ℝ (x-y) p) =
      inner ℝ (x-y) p/h := by field_simp [Real.pi_ne_zero,hh.ne'] <;> ring
  rw [he]

theorem left_continuous (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a)
    (hk : Continuous (Function.uncurry κ)) (hh : 0 < h) :
    Continuous (Function.uncurry (left h κ a)) := by
  obtain ⟨hc,hj⟩ := complex_symbol_data ha hs
  let g := fun q : Phase ↦ (q.1,(2*Real.pi*h)⁻¹ • (q.1-q.2))
  have h' : Continuous g := continuous_fst.prodMk
    ((continuous_const (y := (2*Real.pi*h)⁻¹)).smul (continuous_fst.sub continuous_snd))
  have h₁ := (hk.div_const (((2*Real.pi*h)^2:ℝ):ℂ)).mul
    ((row_joint hc.continuous hj).comp h')
  refine h₁.congr ?_
  intro q
  exact (left_formula hh q.1 q.2).symm

theorem good_left (hh : 0 < h) (hc : Continuous (Function.uncurry (left h κ A.2)))
    (hr : 0 ≤ R) (hκ : ∀ x y, R < ‖x-y‖ → κ x y = 0)
    {L : ℝ} {x : Plane} (hx : ‖x‖ ≤ L) :
    GoodRow h κ A x (Metric.closedBall (0:Plane) (L+R)) := by
  have hz (y : Plane) (hy : y ∉ Metric.closedBall (0:Plane) (L+R)) :
      left h κ A.2 x y = 0 := by
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hy
    have he : R < ‖x-y‖ := by
      rw [norm_sub_rev]
      linarith [norm_sub_norm_le y x]
    simp [left,hκ x y he]
  refine ⟨by simpa using (hx.trans (le_add_of_nonneg_right hr)),
    hc.comp (continuous_const.prodMk continuous_id),?_,hz⟩
  refine (isCompact_closedBall (0:Plane) (L+R)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
  intro y hy
  by_contra h
  exact hy (hz y h)


set_option maxHeartbeats 800000 in
theorem left_uniform (ha : ContDiff ℝ ∞ A.2) (hs : HasCompactSupport A.2)
    (hb : ∀ x, |A.1 x| ≤ B) (hk : Continuous (Function.uncurry κ))
    (hd : ∀ x y, ‖κ x y‖ ≤ D) (hr : 0 ≤ R)
    (hκ : ∀ x y, R < ‖x-y‖ → κ x y = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, 0 < h → Continuous (Function.uncurry (left h κ A.2)) ∧
      ∀ L : ℝ, ∀ x : Plane, ‖x‖ ≤ L →
        GoodRow h κ A x (Metric.closedBall (0:Plane) (L+R)) ∧ rowCost h κ A x ≤ C := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd 0 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  obtain ⟨hc,hk'⟩ := complex_symbol_data ha hs
  obtain ⟨C,hC,hc'⟩ := row_integral hc hk'
  refine ⟨B+D*C+1,by positivity,?_⟩
  intro h hh
  have hj := left_continuous ha hs hk hh
  refine ⟨hj,?_⟩
  intro L x hx
  have hgood := good_left (A := A) hh hj hr hκ hx
  refine ⟨hgood,(add_le_add (hb x) ?_).trans (le_add_of_nonneg_right zero_le_one)⟩
  let s := 2*Real.pi*h
  have hp : 0 < s := by unfold s; positivity
  let f := fun z : Plane ↦ ‖left h κ A.2 x (x - s • z)‖
  let U := inverseIntegral (symbolRow (complexPhaseSymbol A.2) x)
  have hi : Continuous f :=
    (hgood.2.1.comp ((continuous_const (y := x)).sub ((continuous_const (y := s)).smul (continuous_id (X := Plane))))).norm
  have hf (z : Plane) : f z ≤ D/s^2 * ‖U z‖ := by
    have he : s⁻¹ • (x-(x-s • z)) = z := by rw [sub_sub_cancel,inv_smul_smul₀ hp.ne']
    unfold f
    rw [left_formula hh,he,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hd _ _) (sq_nonneg _)) (norm_nonneg _)
  have hj' := (hc' x).1.const_mul (D/s^2)
  have hi' : Integrable f := hj'.mono_nonneg hi.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hf)
  have he (y : Plane) : f (s⁻¹ • (x-y)) = ‖left h κ A.2 x y‖ := by
    unfold f
    rw [smul_inv_smul₀ hp.ne',sub_sub_cancel]
  calc
    (∫ y, ‖left h κ A.2 x y‖) = s^2 * ∫ z, f z := by
      have hu := row_dilation hp x f
      simp_rw [he] at hu
      exact hu
    _ ≤ s^2 * (∫ z, D/s^2 * ‖U z‖) :=
      mul_le_mul_of_nonneg_left (integral_mono hi' hj' hf) (sq_nonneg _)
    _ = D * ∫ z, ‖U z‖ := by rw [integral_const_mul]; field_simp [hp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc' x).2 hD

#print axioms complex_symbol_data
#print axioms left_formula
#print axioms left_continuous
#print axioms good_left
#print axioms left_uniform

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
