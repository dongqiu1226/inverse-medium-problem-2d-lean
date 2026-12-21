import HourBRows
import HourBFine

/-! main.tex 1961–1973. Perform the three Hilbert–Schmidt replacements
before scaling. The k⁻³ remainder from star is retained in both branches
of the minimum, including when the measured mismatch vanishes. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Paper.Stationary Helmholtz.Data Helmholtz.P1S5Flow
open Columns MeasureTheory Filter Set
open scoped Real
set_option maxHeartbeats 1400000

variable {k r t X Z A : ℝ}

def transferCost (A : ℝ) := A*(1+supportCost)+3*A^2

theorem transferCost_nn (ha : 0 ≤ A) : 0 ≤ transferCost A := by
  have := supportCost_pos
  unfold transferCost
  positivity

theorem third_power (hr : 0 < r) : r^((3:ℝ)/2) = r*Real.sqrt r := by
  rw [Real.sqrt_eq_rpow,show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hr,Real.rpow_one]

theorem mul_min_nn (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * min a b = min (c*a) (c*b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h hc)]
  rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h hc)]

theorem star_remainder (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t)
    (hx : 0 ≤ X) (hz : 0 ≤ Z) (hs : X ≤ supportCost*Z) :
    r*Real.sqrt r*t + r^3*X ≤
      (1+supportCost)*Real.sqrt r*transferLoss r t X Z := by
  have hq := supportCost_pos
  have h₁ : r ≤ Real.sqrt r := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hr.le,sq]
    exact mul_le_of_le_one_right hr.le hr'
  have h₂ : r^2 ≤ r := by rw [sq]; exact mul_le_of_le_one_right hr.le hr'
  have he : r^3*X ≤ (1+supportCost)*Real.sqrt r*min (r*X) (r^((3:ℝ)/2)*Z) := by
    rw [third_power hr,mul_min_nn _ _ (by positivity)]
    refine le_min ?_ ?_
    · calc
        _ = 1*r^2*(r*X) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (le_add_of_nonneg_right hq.le) (h₂.trans h₁)
            (sq_nonneg _) (by positivity)
    · calc
        _ = r^2*(r*X) := by ring
        _ ≤ r*(r*(supportCost*Z)) := by gcongr
        _ = supportCost*Real.sqrt r*(r*Real.sqrt r*Z) := by
          rw [show supportCost*Real.sqrt r*(r*Real.sqrt r*Z) =
            supportCost*(Real.sqrt r)^2*r*Z by ring,Real.sq_sqrt hr.le]
          ring
        _ ≤ _ := by gcongr; linarith
  rw [transferLoss,mul_add]
  refine add_le_add ?_ he
  calc
    _ = 1*Real.sqrt r*(t*r) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq.le)
      (Real.sqrt_nonneg _)) (le_add_of_nonneg_right (by positivity))
        (by positivity) (by positivity)

theorem correction_bound {D : ℝ} {ν : Edge} [IsFiniteMeasure ν]
    {P E : Probe} {a b : Medium} (ha : 0 ≤ A) (hr : 0 < r)
    (hp : Columns.finite P) (he : Columns.finite E)
    (hop : op (interior D) ν P (A*Real.sqrt r)) (hb : rowBudget ν P A)
    (hd : hs (interior D) ν E ≤ A*r*Real.sqrt r) :
    cross (interior D) ν (wt (delta a b) P) E ≤
      A^2*Real.sqrt r * min (r*energyError a b) (r^((3:ℝ)/2)*uniformError a b) := by
  letI := observation_disk_finite D
  have hw := hp.weighted (delta_meas a b) (delta_bound a b)
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have hz : 0 ≤ uniformError a b := norm_nonneg _
  rw [mul_min_nn _ _ (by positivity)]
  refine le_min ?_ ?_
  · refine (cross_bound hw he (hs_nn _ _ _) (op_of_hs hw)).trans ?_
    refine (mul_le_mul (weighted_hs hp ha hb a b) hd (hs_nn _ _ _) (by positivity)).trans_eq ?_
    ring
  · refine (cross_bound hw he (by positivity) (hop.weight (delta_meas a b)
      (delta_bound a b))).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
    rw [third_power hr]
    ring

structure GreenBounds (s : Survey) (o : Observation) (a b : Medium) (k t A : ℝ) : Prop where
  finite₁ : Columns.finite (bulk s o a k)
  finite₂ : Columns.finite (bulk s o b k)
  firstOp : op (interior 1) (perimeter s) (bulk s o a k) (A*Real.sqrt (k⁻¹))
  correctedOp : op (interior 1) (perimeter s) (corrected s a k) (A*Real.sqrt (k⁻¹))
  firstRow : rowBudget (perimeter s) (bulk s o a k) A
  correctedRow : rowBudget (perimeter s) (corrected s a k) A
  difference : hs (interior 1) (perimeter s) (bulk s o b k-bulk s o a k) ≤ A*energyError a b/k⁻¹
  remainder : hs (interior 1) (perimeter s) (bulk s o a k-corrected s a k) ≤
    A*k⁻¹*Real.sqrt (k⁻¹)
  star : cross (interior 1) (perimeter s) (wt (delta a b) (bulk s o a k)) (bulk s o b k) ≤
    A*(k⁻¹*Real.sqrt (k⁻¹)*t + (k⁻¹)^3*energyError a b)

theorem sharp_transfer {s : Survey} {o : Observation} {a b : Medium} {S : Set Medium}
    (hs : s.Valid S) (ha : 0 ≤ A) (hk : 1 ≤ k) (ht : 0 ≤ t) (hmem : a ∈ S)
    (hg : GreenBounds s o a b k t A) :
    s.signal a b k ≤ transferCost A * transferLoss k⁻¹ t (energyError a b) (uniformError a b) := by
  letI := observation_disk_finite 1
  letI : IsFiniteMeasure (perimeter s) := observation_edge_finite _
  have hk₀ := zero_lt_one.trans_le hk
  have hr := inv_pos.mpr hk₀
  have hr' := inv_le_one_of_one_le₀ hk
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have hz : 0 ≤ uniformError a b := norm_nonneg _
  have hP : Columns.finite (corrected s a k) :=
    ⟨_,(hs.jets a hmem).field_bound hk false⟩
  have hW := hg.finite₁
  have hW' := hg.finite₂
  have hT := hW.weighted (delta_meas a b) (delta_bound a b)
  have hE := hW.diff hP
  have h₁ := correction_bound (a:=a) (b:=b) ha hr hW hE hg.firstOp hg.firstRow hg.remainder
  have h₂ := correction_bound (a:=a) (b:=b) ha hr hP hE hg.correctedOp hg.correctedRow hg.remainder
  have h₃ := (cross_bound hT (hW'.diff hW) (by positivity)
    (hg.firstOp.weight (delta_meas a b) (delta_bound a b))).trans
      (mul_le_mul_of_nonneg_left hg.difference (by positivity))
  have h₄ := hg.star.trans (mul_le_mul_of_nonneg_left
    (star_remainder hr hr' ht hx hz (energy_le_uniform a b)) ha)
  have h := replacements (μ:=interior 1) (ν:=perimeter s)
    hP hW hW' (delta_meas a b) (delta_bound a b)
  have hsum := h.trans (add_le_add (add_le_add (add_le_add h₄ h₃) h₁) h₂)
  let L := transferLoss k⁻¹ t (energyError a b) (uniformError a b)
  have hmin : 0 ≤ min (k⁻¹*energyError a b) (k⁻¹^((3:ℝ)/2)*uniformError a b) := by positivity
  have hmin' : min (k⁻¹*energyError a b) (k⁻¹^((3:ℝ)/2)*uniformError a b) ≤ L :=
    le_add_of_nonneg_left (by positivity)
  have hnon : energyError a b*uniformError a b/k⁻¹ ≤ L :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ t*k⁻¹)).trans
      (le_add_of_nonneg_right hmin)
  have hw : 0 ≤ A^2*Real.sqrt (k⁻¹) := by positivity
  have hq : Real.sqrt k * Real.sqrt (k⁻¹) = 1 := by
    rw [Real.sqrt_inv,mul_inv_cancel₀ (Real.sqrt_pos.mpr hk₀).ne']
  rw [signal_exact]
  refine (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)).trans ?_
  calc
    _ ≤ Real.sqrt k * (A*((1+supportCost)*Real.sqrt (k⁻¹)*L) +
        A^2*Real.sqrt (k⁻¹)*L + A^2*Real.sqrt (k⁻¹)*L + A^2*Real.sqrt (k⁻¹)*L) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have hsmall := mul_le_mul_of_nonneg_left hmin' hw
      refine add_le_add (add_le_add (add_le_add le_rfl ?_) hsmall) hsmall
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hnon hw)
      exact le_of_eq (by ring)
    _ = transferCost A * L := by
      rw [show A*((1+supportCost)*Real.sqrt (k⁻¹)*L) +
          A^2*Real.sqrt (k⁻¹)*L + A^2*Real.sqrt (k⁻¹)*L + A^2*Real.sqrt (k⁻¹)*L =
          Real.sqrt (k⁻¹)*(transferCost A*L) by unfold transferCost; ring,
        ← mul_assoc,hq,one_mul]

#print axioms sharp_transfer
end Helmholtz.Simple.Upper
end
