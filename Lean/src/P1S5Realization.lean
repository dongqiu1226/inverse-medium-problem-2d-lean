import P1S5FlatProof
import Helmholtz.P1S5StationaryGain
import FiniteAreaProof

/-!
Class C. Lemma 5.9, source/main.tex 3005–3018, 3171–3218.
Use the actual profile of Lemma B.1. The angular comparison includes
existence of the two stationary jets and uniform estimates for every
choice of roots. No estimate for real travel times is assumed or used.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.Concentration.Lines Helmholtz.P1ChordArea
open Helmholtz.P1JetBound Helmholtz.P1Flow MeasureTheory Real Set
open scoped ENNReal
set_option maxHeartbeats 1900000

def Critical (J : ℕ) (Φ : PhaseJet) (z : Pair) :=
  AngleRoot J Φ (start z) (finish z) z.1

def BoundAt (J : ℕ) (Φ Ψ : PhaseJet) (z : Pair) (h C : ℝ) :=
  (∃ a, Critical J Φ z a) ∧ (∃ b, Critical J Ψ z b) ∧
  ∀ a b, Critical J Φ z a → Critical J Ψ z b → ∀ j ≤ J,
    let d := substituted Φ J (start z) (finish z) z.1 a 0 j -
      substituted Ψ J (start z) (finish z) z.1 b 0 j
    (|sin z.1| < 1/8 → d = 0) ∧ ‖d‖ ≤ C*h^((J:ℝ)+4)

variable {J D r : ℕ} {κ c m h : ℝ} {E : Set Plane} {U V : ListField}

theorem phase_lead (U : ListField) (h : ℝ) {z : Pair} (hz : z ∈ valid) :
    (fun t => phase U h 0 (finish z) t-phase U h 0 (start z) t) =
      lead ‖finish z-start z‖ z.1 := by
  funext t
  have he := chord_cosine (start z) (finish z) z.1 1 t (chord_direction hz).1
  rw [show chord (start z) (finish z) 1=finish z by simp [chord],one_mul] at he
  simp only [phase,← Complex.ofReal_sub,he,lead]

theorem has_root (J : ℕ) (U : ListField) (h : ℝ) {z : Pair} (hz : z ∈ valid) :
    ∃ a, Critical J (phase U h) z a := by
  have ht := (chord_direction hz).2.1
  have hn : (‖finish z-start z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have he := leading_derivatives ‖finish z-start z‖ z.1
  have hp := phase_lead U h hz
  unfold lead at hp
  dsimp only at he
  rw [← hp] at he
  apply solve_stationarity
    (fun j a => substituted (phase U h) J (start z) (finish z) z.1 a 1 j) _ hn J
  · intro a
    simpa [substituted] using he.1
  exact fun _ hj hj' => stationarity_step _ _ _ _ _ he.2 hj hj'

theorem combined_gain (hm : 5 ≤ m) (ho : Oblique J E 1 (m-5/2) (phase U) (phase V))
    (hf : Flat J E 1 (phase U) (phase V)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioo 0 1, ∀ z ∈ safe E h,
      BoundAt J (phase U h) (phase V h) z h C := by
  obtain ⟨C,hC,hg⟩ := angle_gain (F:=(localFrame E 1).restrict (P1JetBound.steep (localFrame E 1)))
    (Φ:=fun w => phase U w.val.val.1) (Ψ:=fun w => phase V w.val.val.1) (by linarith : 0 ≤ m-5/2)
    (L:=fun w => ‖finish w.val.val.2-start w.val.val.2‖)
    (fun w => (height w.val).le.trans w.val.property.1.2.le)
    (fun _ => rfl) (fun w => (chord_direction w.val.property.2.1).2)
    (fun w => phase_lead U w.val.val.1 w.val.property.2.1)
    (fun w => phase_lead V w.val.val.1 w.val.property.2.1)
    (oblique_angles le_rfl ho)
  refine ⟨C,hC,?_⟩
  intro h hh z hz
  refine ⟨has_root J U h hz.1,has_root J V h hz.1,?_⟩
  intro a b ha hb j hj
  dsimp only
  rcases lt_or_ge |sin z.1| (1/8) with hv|hv
  · obtain ⟨W,hw,hu,ht⟩ := hf h hh z hz hv
    rw [common_generator hw hu ht ha hb j hj,sub_self,norm_zero]
    exact ⟨fun _ => rfl,by have := hh.1; positivity⟩
  let w : Sample E 1 := ⟨(h,z),hh,hz⟩
  refine ⟨fun h => False.elim (hv.not_gt h),?_⟩
  have he := hg ⟨w,hv⟩ a b ha hb j hj
  have hu : ‖((localFrame E 1).restrict (P1JetBound.steep (localFrame E 1))).H ⟨w,hv⟩‖ = h := height w
  rw [hu] at he
  exact he

theorem excluded_measure (E : Set Plane) (hE : MeasurableSet E) (hh : 0 < h) :
    volume (valid \ safe E h) ≤ ENNReal.ofReal (8*h^2) * volume E := by
  have ht : valid \ safe E h ⊆ actualBad h (coordinates ⁻¹' E) := by
    intro z hz
    by_contra he
    exact hz.2 ⟨hz.1,he⟩
  refine (measure_mono (ht.trans (actual_subset h _))).trans
    ((two_chart_area hh _).trans_eq ?_)
  rw [coordinate_measure E hE]

theorem actual_angular_comparison (hc : 0 < c) (hc' : c < 1/32) (hr : 6 ≤ r)
    (hD : max 20 (r+8) ≤ D) (hd : 2*(3*J)+J+4 ≤ D) (hm : 5 ≤ m) (κ : ℝ) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (U V : ListField) (B C K : ℝ),
      AreaWitness c r D q G ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 < K ∧
      Built G κ m B J left U ∧ Built G κ m C J right V ∧
      ∀ h ∈ Ioo 0 1, let E := tsupport (lineIntegral q); volume (valid \ safe E h) ≤ ENNReal.ofReal (8*h^2)*volume E ∧
      ∀ z ∈ safe E h, BoundAt J (phase U h) (phase V h) z h K := by
  obtain ⟨q,G,hw⟩ := finite_area_goal c hc hc' r D hr hD
  obtain ⟨B,C,U,V,hB,hC,hu,hv,ho,hf⟩ := build_comparison hw hd hc hc' κ m
  obtain ⟨K,hK,h⟩ := combined_gain hm ho hf
  exact ⟨q,G,U,V,B,C,K,hw,hB,hC,hK,hu,hv,fun t ht =>
    ⟨excluded_measure _ (isClosed_tsupport _).measurableSet ht.1,h t ht⟩⟩

#print axioms phase_lead
#print axioms has_root
#print axioms combined_gain
#print axioms excluded_measure
#print axioms actual_angular_comparison
end Helmholtz.P1S5Flow
end
