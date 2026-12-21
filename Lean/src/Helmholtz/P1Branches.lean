import Helmholtz.P1DistanceCoefficients
import Helmholtz.P1Generator

/-!
Class C. Lemma 5.9, source/main.tex 3183–3218.
Put the two angular cases together. All constants are uniform on the
joint space of the chord and the scale, even if the exceptional set
moves with the scale.
-/
noncomputable section
namespace Helmholtz.P1JetBound
open Helmholtz.Concentration Helmholtz.P1Flow Set
set_option maxHeartbeats 900000
variable {W : Type*} {J : ℕ} {F : Frame W}
variable {Φ Ψ : W → PhaseJet} {L : W → ℝ} {d e : W → ℝ → ℝ}

def Frame.restrict (F : Frame W) (S : Set W) : Frame S where
  z w := F.z w
  z' w := F.z' w
  θ w := F.θ w
  H w := F.H w
  L w := F.L w
  ne w := F.ne w
  inv w := F.inv w

def steep (F : Frame W) : Set W := {w | 1/8 ≤ |Real.sin (F.θ w)|}

def Horizontal (F : Frame W) (J : ℕ) (Φ Ψ : W → PhaseJet) :=
  ∀ w, |Real.sin (F.θ w)| < 1/8 →
    ∃ U : ℝ → PhaseJet, GeneratorFlow J U (F.z w) (F.z' w) (F.θ w) ∧
      SameJets J (U 1) (Φ w) (F.z w) (F.z' w) (F.θ w) ∧
      SameJets J (U 0) (Ψ w) (F.z w) (F.z' w) (F.θ w)

theorem all_chords {α : ℝ} (ha : 0 ≤ α)
    (hH : ∀ w, ‖F.H w‖ ≤ 1) (hl : ∀ w, F.L w = (L w : ℂ))
    (hL : ∀ w, 1/2 ≤ L w ∧ L w ≤ 1)
    (hΦ : Leading F Φ L) (hΨ : Leading F Ψ L)
    (hd : Fits F J Φ d) (he : Fits F J Ψ e)
    (hAng : AngularEstimates (F.restrict (steep F)) J
      (fun w => Φ w) (fun w => Ψ w) α)
    (hflow : Horizontal F J Φ Ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, ∀ j ≤ J,
      |distanceCoeff (d w) j - distanceCoeff (e w) j| ≤ C * ‖F.H w‖^((J:ℝ)+2) := by
  obtain ⟨C,hC,h⟩ := distance_coefficients
    (F := F.restrict (steep F)) (L := fun w => L w)
    (d := fun w => d w) (e := fun w => e w) ha
    (fun w => hH w) (fun w => hl w) (fun w => hL w)
    (fun w => hΦ w) (fun w => hΨ w) (fun w => hd w) (fun w => he w) hAng
  refine ⟨C,hC,fun w j hj => ?_⟩
  rcases le_or_gt (1/8) |Real.sin (F.θ w)| with hv|hh
  · exact h ⟨w,hv⟩ j hj
  obtain ⟨U,hu,hp,hq⟩ := hflow w hh
  obtain ⟨a,ha',ha''⟩ := hd w
  obtain ⟨b,hb',hb''⟩ := he w
  have ht := common_generator hu hp hq ha' hb' j hj
  rw [ha'' j hj,hb'' j hj] at ht
  rw [Complex.ofReal_injective ht,sub_self,abs_zero]
  positivity

#print axioms all_chords
end Helmholtz.P1JetBound
end
