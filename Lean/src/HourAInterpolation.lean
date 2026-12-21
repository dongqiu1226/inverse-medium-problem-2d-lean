import HourAGraph
import ScLemma47Sobolev

/-!
Lemma 4.7. A two-scale proof of the tested column bound. A frequency
split at h^(-1/4) costs h^(-1/4) in the pointwise bound of the lower
part and gives h^(1/16) in the L² norm of the upper part. The latter
gain suffices since the smoothing remainder has order 23/16. This
argument avoids using a fractional Sobolev embedding as a hypothesis.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter FourierTransform
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Nontrapping.AngularRows (ColumnBound)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled physicalFrame Acts)
open Helmholtz.P1Low (low budget low_bound)
open scoped ContDiff SchwartzMap

variable {v : Signal} {h C A : ℝ} {r : RowFamily}

theorem qWeight_scaled (ξ : Plane) : qWeight (turn • ξ) = bracket ξ ^ (1/4:ℝ) := by
  have hp : 0 < bracket ξ := by unfold bracket; positivity
  have he : weight (chart (turn • ξ)) = bracket ξ := by
    simp only [weight,chart.norm_map,bracket,scaled,mul_one,turn]
  have he' : (bracket ξ ^ (1/4:ℝ))^4 = bracket ξ := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  apply (pow_left_inj₀ (qWeight_pos _).le (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [qWeight_four,he,he']

theorem qMass_scaled (v : Signal) (ξ : Plane) :
    ‖((bracket ξ ^ (1/4:ℝ):ℝ):ℂ) * physicalFrame v ξ‖^2 =
      turn^2*qMass v (turn • ξ) := by
  have hp := turn_pos
  rw [norm_mul,Complex.norm_of_nonneg (by unfold bracket; positivity),qMass,qWeight_scaled,
    ang,inv_smul_smul₀ hp.ne',norm_smul,Real.norm_of_nonneg (by positivity)]
  change (bracket ξ ^ (1/4:ℝ)*‖physicalFrame v ξ‖)^2 =
    turn^2 * (bracket ξ ^ (1/4:ℝ)*(turn⁻¹*‖physicalFrame v ξ‖))^2
  field_simp <;> ring

/-- The angular and cycles conventions give exactly the same quarter
norm. The Jacobian cancels the squared angular normalization. -/
theorem realTest.quarter (hv : realTest v) : quarterPrior v (qNorm v) := by
  let z := fun ξ => ((bracket ξ ^ (1/4:ℝ):ℝ):ℂ) * physicalFrame v ξ
  have hc : Continuous (fun ξ => ((bracket ξ ^ (1/4:ℝ):ℝ):ℂ)) := by
    unfold bracket scaled
    fun_prop (disch := first | positivity | (intro ξ; positivity))
  have hm : AEStronglyMeasurable z volume :=
    hc.aestronglyMeasurable.mul (Lp.memLp (physicalFrame v)).aestronglyMeasurable
  have he (ξ : Plane) : ‖z ξ‖^2 = turn^2*qMass v (turn • ξ) := qMass_scaled v ξ
  have hi : Integrable (fun ξ => ‖z ξ‖^2) := by
    simp_rw [he]
    exact (hv.1.comp_smul turn_pos.ne').const_mul _
  have ht := (memLp_two_iff_integrable_sq_norm hm).mpr hi
  let w : Signal := ht.toLp z
  have hw : (w : Plane → ℂ) =ᵐ[volume] z := ht.coeFn_toLp
  refine ⟨w,hw,?_⟩
  have hsq : ‖w‖^2 = ∫ ξ, qMass v ξ := by
    rw [signal_energy]
    have hchange := Measure.integral_comp_smul_of_nonneg volume (qMass v) turn
      (hR := turn_pos.le)
    rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,smul_eq_mul] at hchange
    calc
      _ = ∫ ξ, turn^2*qMass v (turn • ξ) := by
        apply integral_congr_ae
        filter_upwards [hw] with ξ hξ
        rw [hξ,he]
      _ = _ := by
        rw [integral_const_mul,hchange,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2
          turn_pos.ne'),one_mul]
  exact Real.le_sqrt_of_sq_le hsq.le

def SplitCost (A : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ v, realTest v → ∃ u : Signal,
    (∀ᵐ x ∂(volume : Measure Plane), ‖u x‖ ≤ A*h^(-1/4:ℝ)*qNorm v) ∧
    ‖v-u‖ ≤ h^(1/16:ℝ)*qNorm v

theorem split_cost_exists : ∃ A : ℝ, 0 ≤ A ∧ SplitCost A := by
  obtain ⟨β,θ,B,P,hb,_,hB,_,_,_⟩ := choose_filter (show (0:ℝ) < 1 by norm_num)
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ β) :=
    (plateau_compact (show plateau β 1 (2*1) from hb)).comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ β) := Complex.ofRealCLM.contDiff.comp hb.1
  let b := hc.toSchwartzMap hd
  have hp := turn_pos
  let A := budget b turn⁻¹
  have ha : 0 ≤ A := by unfold A budget; positivity
  refine ⟨A,ha,?_⟩
  intro h hh v hv
  let t := h^(1/4:ℝ)
  have ht : 0 < t := by unfold t; positivity
  let u := B t v
  have he : (𝓕 u : Signal) =ᵐ[volume] low b t turn⁻¹ v := by
    filter_upwards [hB t ht v] with ξ hξ
    change physicalFrame (B t v) ξ = (β ((t/turn⁻¹) • ξ):ℂ)*physicalFrame v ξ
    rwa [div_inv_eq_mul,mul_comm t]
  obtain ⟨hi,hl⟩ := low_bound b ht (inv_pos.mpr hp) v
  have hu : Integrable (⇑(𝓕 u : Signal)) := hi.congr he.symm
  refine ⟨u,?_,?_⟩
  · have hi' := Helmholtz.P1Quarter.inverse_rep (𝓕 u) hu
    rw [fourierInv_fourier_eq] at hi'
    filter_upwards [hi'] with x hx
    rw [hx,Real.fourierInv_eq_fourier_neg]
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ Plane) (⇑(𝓕 u : Signal)) (-x)).trans ?_
    rw [integral_congr_ae (he.mono fun _ hx => congrArg norm hx)]
    have hz : t⁻¹ = h^(-1/4:ℝ) := by
      rw [show (-1/4:ℝ) = -(1/4) by norm_num,Real.rpow_neg hh.le]
    rw [hz] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (qMass_norm v hv.1)
      (by change 0 ≤ A*_; positivity))
  · have hv' := quarter_tail ht (show (0:ℝ) < 1 by norm_num) hb hB hv.quarter
    unfold t at hv'
    rw [Real.one_rpow,one_mul,← Real.rpow_mul hh.le,
      show (1/4:ℝ)*(1/4) = 1/16 by norm_num] at hv'
    exact hv'

/-- A squared triangle bound permits integration of each piece with
its own estimate. -/
theorem split_product {u r : ℂ} {x y S T : ℝ}
    (hx : ‖u‖ ≤ x) (hy : ‖r‖ ≤ y)
    (hs : 0 ≤ S) (ht : S ≤ T) :
    (‖u+r‖*S)^2 ≤ 2*x^2*S^2 + 2*T^2*y^2 := by
  have hy' := (norm_nonneg r).trans hy
  have h := mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hx hy)) hs
  rw [add_mul] at h
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hy'))
  exact (pow_le_pow_left₀ (by positivity) h' 2).trans (by nlinarith [sq_nonneg (x*S-y*T)])

def colCost (A C : ℝ) := 2*(A+1)*C

theorem tested_quarter (split : SplitCost A) (ha : 0 ≤ A) (hh : 0 < h) (hu : h ≤ 1)
    (hc : 0 ≤ C) (hr : rowControl r C) (hc' : ColumnBound r (C*h^(1/2:ℝ)))
    (hv : realTest v) :
    ColumnBound (multiplyRow v r) (colCost A C*h^(1/16:ℝ)*qNorm v) := by
  intro g
  obtain ⟨u,hl,hh'⟩ := split h hh v hv
  let X := A*h^(-1/4:ℝ)*qNorm v
  let Y := ‖g‖*C
  have hx : 0 ≤ X := by unfold X qNorm; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hq := (norm_nonneg _).trans (qMass_norm v hv.1)
  have hi := column_integrable (multiply_size hr.1.1 hc (Eventually.of_forall hr.2) v).1 g
  obtain ⟨hi',hb⟩ := hc' g
  have h1 := hi'.const_mul (2*X^2)
  have h2 := (Lp.memLp (v-u)).norm.integrable_sq.const_mul (2*Y^2)
  refine ⟨hi,(integral_mono_ae hi (h1.add h2) ?_).trans ?_⟩
  · filter_upwards [hl,Lp.coeFn_sub v u] with x hx' he
    rw [multiplyRow,inner_smul_right,norm_mul]
    have hvx : v x = u x + (v-u) x := by rw [he,Pi.sub_apply]; abel
    have hm := split_product hx' (le_refl ‖(v-u) x‖) (norm_nonneg (inner ℂ g (r x)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hr.2 x) (norm_nonneg _)))
    rw [← hvx] at hm
    exact hm
  simp only [Pi.add_apply]
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,← signal_energy]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh' 2) (by positivity))).trans ?_
  have he : h^(-1/4:ℝ)*h^(1/2:ℝ) ≤ h^(1/16:ℝ) := by
    rw [← Real.rpow_add hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num)
  have hp : X*(C*h^(1/2:ℝ)) ≤ A*C*h^(1/16:ℝ)*qNorm v := by
    calc
      _ = A*C*(h^(-1/4:ℝ)*h^(1/2:ℝ))*qNorm v := by unfold X; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hq
  calc
    _ = 2*(X*(C*h^(1/2:ℝ)))^2*‖g‖^2 + 2*Y^2*(h^(1/16:ℝ)*qNorm v)^2 := by ring
    _ ≤ 2*(A*C*h^(1/16:ℝ)*qNorm v)^2*‖g‖^2 + 2*Y^2*(h^(1/16:ℝ)*qNorm v)^2 :=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
          (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) le_rfl
    _ = (2*A^2+2)*((C*h^(1/16:ℝ)*qNorm v)^2 * ‖g‖^2) := by unfold Y; ring
    _ ≤ (2*(A+1))^2*((C*h^(1/16:ℝ)*qNorm v)^2 * ‖g‖^2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A]) (by positivity)
    _ = _ := by unfold colCost; ring

end Helmholtz.Nontrapping.ShellGain
end
