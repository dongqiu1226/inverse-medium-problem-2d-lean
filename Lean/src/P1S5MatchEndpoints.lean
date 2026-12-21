import P1S5PathEnd
import P1S5Horizontal

/-!
Class C. Lemma 5.9, source/main.tex 3171–3198.
For every nonexceptional nearly horizontal chord the interpolating
phase has the correct endpoint differences at times zero and one,
including every derivative used by the stationary equations.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.P1ChordArea
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
open Helmholtz.P1Flow
set_option maxHeartbeats 1700000

variable {G : Plane → ℂ} {J D r : ℕ} {h c κ m B C : ℝ} {z : Pair}
    {U V : ListField} {q : Plane → ℝ}

theorem path_matches_initial (J : ℕ) (V : ListField) (G : Plane → ℂ) (κ h m : ℝ)
    (z : Pair) :
    SameJets J (path J V G κ h m 0) (phase V h) (start z) (finish z) z.1 := by
  intro i hi l _
  unfold table
  rw [path_initial J V G κ h m i hi,path_initial J V G κ h m i hi]

theorem path_matches_final (hw : AreaWitness c r D q G) (hg : ConeDecay G c D)
    (hd : 2*(3*J)+J+4 ≤ D) (hc : 0 < c) (hc' : c < 1/32)
    (hu : Built G κ m B J left U) (hv : Built G κ m C J right V)
    (hh : h ∈ Ioc 0 1) (hz : z ∈ safe (tsupport (lineIntegral q)) h)
    (hs : |sin z.1| < 1/8) :
    SameJets J (path J V G κ h m 1) (phase U h) (start z) (finish z) z.1 := by
  obtain ⟨h₁,h₂⟩ := border hz.1
  obtain ⟨he,hf⟩ := outside_both hc' hz.1 hs
  have hs₁ : ‖start z‖ ≤ 1 := by linarith
  have hs₂ : ‖finish z‖ ≤ 1 := by linarith
  intro i hi l hl
  cases i with
  | zero => rfl
  | succ i =>
    have hn : i < J := by omega
    rw [path_table hg (by omega : 2*(2*J)+3 ≤ D) hv hh hs₁ hs₂ 1 z.1 _ hi l hl]
    have ha := path_end hg hd hc hu hv hh h₁ he (θ:=z.1)
      (common_action hw hh.1 hz (-halfChord z) κ m) hn hl
    have hb := path_end hg hd hc hu hv hh h₂ hf (θ:=z.1)
      (common_action hw hh.1 hz (halfChord z) κ m) hn hl
    rw [hb,ha,table]
    have ht := (enlarge hh.1 (le_max_left _ (B*gain J h (start z)))
      (hu.correct hh hs₂ hn)).sub_jet
      (enlarge hh.1 (le_max_right _ _) (hu.correct hh hs₁ hn)) hl
    rw [ht]
    rfl

#print axioms path_matches_initial
#print axioms path_matches_final
end Helmholtz.P1S5Flow
end
