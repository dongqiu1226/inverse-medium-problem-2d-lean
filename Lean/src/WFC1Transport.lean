import WFC1Edge

/-! TeX 2431–2479. At a source and its nearest neighbour compare
translated inhomogeneous fields. Only in the open source-free segment
does the spherical half-turn act. The phase in both physical directions
is the same. Reversing the labelling requires inverting that phase. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip

variable {r : ℕ} {k : ℝ} {P : ℕ → LocalOp} {G : LocalOp}
    {B : Waves area →L[ℂ] ℂ} {u : Waves area} {n : ℕ} {rev : Bool} {ε : ℝ}

def Half {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (rev : Bool) (c : ℂ) (v w : Y) (ε : ℝ) : Prop :=
  if rev then ‖v - c • w‖ ≤ ε else ‖w - c • v‖ ≤ ε

theorem half_ratio {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {v w : Y} {c : ℂ} (hc : ‖c‖ = 1) (i : ℕ) (h : Half rev c v w ε) :
    ‖w - (carrier rev c (i+1)/carrier rev c i) • v‖ ≤ ε := by
  rw [carrier_next hc]
  cases rev with
  | false => exact h
  | true =>
    have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];exact one_ne_zero)
    change ‖w - c⁻¹ • v‖ ≤ ε
    have ht := norm_smul c (w - c⁻¹ • v)
    rw [smul_sub,smul_inv_smul₀ hn,hc,one_mul,norm_sub_rev] at ht
    exact ht.ge.trans h

def NearSource (r : ℕ) (P : ℕ → LocalOp) (G : LocalOp) (rev : Bool)
    (y : GlobalWave) (ε : ℝ) :=
  ∀ i < 2^r, ∀ j < 2^r, follows rev i j → i ≤ j+1 → j ≤ i+1 →
  ∀ a < 2^r, ∀ b < 2^r, i+b = a+j →
    ‖traceAt r P G i y j - traceAt r P G a y b‖ ≤ ε

def ClearSegment (r : ℕ) (P : ℕ → LocalOp) (G : LocalOp) (rev : Bool)
    (y : GlobalWave) (c : ℂ) (ε : ℝ) :=
  ∀ i < 2^r, ∀ j, j+1 < 2^r → follows rev i j → follows rev i (j+1) →
    i ≠ j → i ≠ j+1 → Half rev c (traceAt r P G i y j) (traceAt r P G i y (j+1)) ε

theorem launch_half {y : GlobalWave} (hs : NearSource r P G rev y ε)
    (ht : ClearSegment r P G rev y (clock r k) ε) (i : ℕ) (hi : i < 2^r) :
    let x := launch i (newVisit r k P G rev y) (traceAt r P G i y)
    ∀ j, j+1 < 2^r → follows rev i j → follows rev i (j+1) →
      Half rev (clock r k) (x j) (x (j+1)) ε := by
  have hn : clock r k ≠ 0 := norm_ne_zero_iff.mp (by rw [clock_unit];exact one_ne_zero)
  intro x j hj ha hb
  by_cases he : i = j
  · subst i
    cases rev with
    | true => simp [follows] at hb
    | false =>
      simp only [x,launch,if_true,if_neg (show j+1 ≠ j by omega),if_false,Half,
        newVisit,Bool.false_eq_true,smul_inv_smul₀ hn]
      exact hs j hi (j+1) hj hb (by omega) le_rfl 0 (by omega) 1 (by omega) (by omega)
  by_cases he' : i = j+1
  · subst i
    cases rev with
    | false => simp [follows] at ha
    | true =>
      simp only [x,launch,if_pos rfl,if_neg (Ne.symm he),if_false,Half,
        newVisit,if_true,smul_inv_smul₀ hn]
      exact hs (j+1) hi j (by omega) ha le_rfl (by omega) 1 (by omega) 0 (by omega) (by omega)
  simp only [x,launch,if_neg (Ne.symm he),if_neg (Ne.symm he')]
  exact ht i hi j hj ha hb he he'

theorem repeat_bound {y : GlobalWave} (hs : NearSource r P G rev y ε)
    (i : ℕ) (hi : i < 2^r) :
    ‖P i (G (liftPatch (spacing r) i y)) - sgn r i • liftPatch (spacing r) i
      (repeatVisit r P G y)‖ ≤ ε := by
  rw [incoming_eq (spacing r) P (G (liftPatch (spacing r) i y)) hi,← smul_sub,← map_sub]
  have hu := ((liftPatch (spacing r) i).le_opNorm
    (traceAt r P G i y i - repeatVisit r P G y)).trans
    (mul_le_mul_of_nonneg_right (lift_contract _ _) (norm_nonneg _))
  rw [one_mul] at hu
  have hh := hu.trans (hs i hi i hi (by simp [follows]) (by omega) (by omega)
    0 (by omega) 0 (by omega) (by omega))
  rcases sign_unit r i hi with h|h <;> simp only [h,neg_smul,one_smul,norm_neg] <;> exact hh

set_option maxHeartbeats 1300000 in
theorem local_of_segments
    (ha : ∀ j, j+1 < 2^r →
      Half rev (clock r k) (incoming r (spacing r) P u j)
        (incoming r (spacing r) P u (j+1)) ε)
    (hb : ∀ y, reachable r k P G u rev n y → ∀ j, j+1 < 2^r →
      Half (!rev) (clock r k) (B (liftPatch (spacing r) j y))
        (B (liftPatch (spacing r) (j+1) y)) ε)
    (hs : ∀ m < n, ∀ y, reachable r k P G u rev m y → NearSource r P G rev y ε)
    (ht : ∀ m < n, ∀ y, reachable r k P G u rev m y →
      ClearSegment r P G rev y (clock r k) ε)
    (hw : ∀ m < n, ∀ y, reachable r k P G u rev m y → ∀ i < 2^r, ∀ j < 2^r,
      ¬follows rev i j → ‖P j (G (liftPatch (spacing r) i y))‖ ≤ ε) :
    LocalEstimates r k P G B u n rev ε := by
  refine ⟨fun j hj => half_ratio (clock_unit r k) j (ha j hj),
    fun y hy j hj => half_ratio (clock_unit r k) j (hb y hy j hj),
    fun m hm y hy => repeat_bound (hs m hm y hy),?_,hw⟩
  intro m hm y hy i hi x j hj h₁ h₂
  exact half_ratio (clock_unit r k) j
    (launch_half (hs m hm y hy) (ht m hm y hy) i hi j hj h₁ h₂)

#print axioms local_of_segments
#print axioms half_ratio
#print axioms launch_half
#print axioms repeat_bound
end Helmholtz.Instability.P1HS.Cone.WFC1

