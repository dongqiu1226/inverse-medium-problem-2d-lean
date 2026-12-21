import Helmholtz.P1S5Endpoints
import CoFlowLocality

/-!
Class C. Lemma 5.9, source/main.tex 3171–3186.
The two endpoints have the advertised common intercept. For a
nearly horizontal chord both lie outside the strip in either
orientation, and at each endpoint the inverse flow can be replaced
by the forward flow away from the exceptional support.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Set Real
set_option maxHeartbeats 1350000

variable {c h κ m : ℝ} {z : Pair} {G : Plane → ℂ} {q : Plane → ℝ} {D r : ℕ}

theorem intercept_endpoint (z : Pair) (s : ℝ) : intercept (endpoint z s) z.1 = z.2 := by
  change (z.2*cos z.1+s*sin z.1)*cos z.1-(-z.2*sin z.1+s*cos z.1)*sin z.1 = _
  linear_combination z.2*(sin_sq_add_cos_sq z.1)

theorem outside_strip (hc : c < 1/32) (hz : z ∈ valid)
    (hs : |sin z.1| < 1/8) (s : ℝ) (hr : 1/4 ≤ |s|) :
    c < |endpoint z s 0| := by
  have hu : 1/2 ≤ |cos z.1| := by
    nlinarith [sin_sq_add_cos_sq z.1,sq_abs (sin z.1),sq_abs (cos z.1),
      abs_nonneg (cos z.1),pow_le_pow_left₀ (abs_nonneg _) hs.le 2]
  have he : s*cos z.1 = endpoint z s 0 + z.2*sin z.1 := by
    change s*cos z.1 = -z.2*sin z.1+s*cos z.1+z.2*sin z.1
    ring
  have ha := abs_add_le (endpoint z s 0) (z.2*sin z.1)
  rw [← he,abs_mul,abs_mul] at ha
  linarith [mul_le_mul hr hu (by norm_num) (abs_nonneg _),
    mul_le_mul hz.2 hs.le (abs_nonneg _) (by norm_num)]

theorem outside_both (hc : c < 1/32) (hz : z ∈ valid) (hs : |sin z.1| < 1/8) :
    c < |start z 0| ∧ c < |finish z 0| := by
  have ht := (halfChord_bounds hz).2.1.trans (le_abs_self _)
  exact ⟨outside_strip hc hz hs _ (by rw [abs_neg];exact ht),outside_strip hc hz hs _ ht⟩

theorem safe_slope {E : Set Plane} (hz : z ∈ safe E h) :
    cos z.1 ≠ 0 ∧ slopePair h z.1 z.2 ∉ E := by
  exact ⟨fun hn => hz.2 ⟨hz.1.1,hz.1.2,Or.inl hn⟩,
    fun hn => hz.2 ⟨hz.1.1,hz.1.2,Or.inr hn⟩⟩

theorem common_action (hw : AreaWitness c r D q G) (hh : 0 < h)
    (hz : z ∈ safe (tsupport (lineIntegral q)) h) (s κ m : ℝ) :
    let a := dataAt (generator G κ h m) (endpoint z s) z.1
    action a = (action (barData a)).symm := by
  obtain ⟨hc,he⟩ := safe_slope hz
  exact same_action_off_support hw hh hc (by rwa [intercept_endpoint])

#print axioms intercept_endpoint
#print axioms outside_strip
#print axioms outside_both
#print axioms safe_slope
#print axioms common_action
end Helmholtz.P1ChordArea
end
