import P1S5PathEquation
import P1S5MatchEndpoints

/-!
Class C. Lemma 5.9, source/main.tex 3171–3218.
Verify the actual common-generator condition on all nearly horizontal
chords, and construct the two phase lists satisfying both angular
comparisons from the original area witness.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.P1S5Taylor Helmholtz.P1ChordArea
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
open Helmholtz.P1Flow
set_option maxHeartbeats 1950000

variable {G : Plane → ℂ} {J D r : ℕ} {h c κ m B C : ℝ} {z : Pair}
    {U V : ListField} {q : Plane → ℝ}

theorem path_leading (hz : z ∈ valid) (J : ℕ) (V : ListField) (G : Plane → ℂ)
    (κ h m s : ℝ) :
    let T := table (path J V G κ h m s) (start z) (finish z) z.1
    T 0 1 = 0 ∧ T 0 2 = -(‖finish z-start z‖:ℂ) := by
  have he : (fun t => path J V G κ h m s 0 (finish z) t -
      path J V G κ h m s 0 (start z) t) =
      fun t : ℝ => ((‖finish z-start z‖ * cos (t-z.1):ℝ):ℂ) := by
    funext t
    have hu := chord_cosine (start z) (finish z) z.1 1 t (chord_direction hz).1
    rw [show chord (start z) (finish z) 1=finish z by simp [chord],one_mul] at hu
    simp only [path,← Complex.ofReal_sub,hu]
  simp only [table,he]
  exact leading_derivatives _ _

theorem path_generator (hg : ConeDecay G c D) (hd : 2*(2*J)+3 ≤ D)
    (hv : Built G κ m C J right V) (hh : h ∈ Ioc 0 1) (hz : z ∈ valid)
    (hc : cos z.1 ≠ 0) :
    GeneratorFlow J (path J V G κ h m) (start z) (finish z) z.1 := by
  obtain ⟨h₁,h₂⟩ := border hz
  have hs : ‖start z‖ ≤ 1 := by linarith
  have hf : ‖finish z‖ ≤ 1 := by linarith
  have hl := (chord_direction hz).2.1
  have hn : (‖finish z-start z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine ⟨(‖finish z-start z‖:ℂ),(z.2:ℂ),normalized (atAxis G κ h m z.1 z.2),
    (fun s => taylor J (forcing J V G κ h m s (finish z) z.1 -
      forcing J V G κ h m s (start z) z.1)),hn,?_,?_,?_,?_⟩
  · exact fun s => (path_leading hz J V G κ h m s).1
  · exact fun s => (path_leading hz J V G κ h m s).2
  · exact path_taylor hg hd hv hh hs hf z.1
  exact path_equation hg hd hv hh hs hf hc (intercept_endpoint z (-halfChord z))
    (intercept_endpoint z (halfChord z))

theorem cone_flat (hw : AreaWitness c r D q G) (hd : 2*(3*J)+J+4 ≤ D)
    (hc : 0 < c) (hc' : c < 1/32) (hu : Built G κ m B J left U)
    (hv : Built G κ m C J right V) :
    Flat J (tsupport (lineIntegral q)) 1 (phase U) (phase V) := by
  intro h hh z hz hs
  have hg := hw.2.2.2.2.2.2
  have ht : h ∈ Ioc 0 1 := ⟨hh.1,hh.2.le⟩
  exact ⟨path J V G κ h m,path_generator hg (by omega : 2*(2*J)+3 ≤ D) hv ht hz.1
    (safe_slope hz).1,path_matches_final hw hg hd hc hc' hu hv ht hz hs,
    path_matches_initial J V G κ h m z⟩

theorem build_comparison (hw : AreaWitness c r D q G) (hd : 2*(3*J)+J+4 ≤ D)
    (hc : 0 < c) (hc' : c < 1/32) (κ m : ℝ) :
    ∃ (B C : ℝ) (U V : ListField), 0 ≤ B ∧ 0 ≤ C ∧
      Built G κ m B J left U ∧ Built G κ m C J right V ∧
      Oblique J (tsupport (lineIntegral q)) 1 (m-5/2) (phase U) (phase V) ∧
      Flat J (tsupport (lineIntegral q)) 1 (phase U) (phase V) := by
  have hg := hw.2.2.2.2.2.2
  obtain ⟨B,hB,U,hu⟩ := build_left hg hd κ m
  obtain ⟨C,hC,V,hv⟩ := build_right hg hd κ m
  exact ⟨B,C,U,V,hB,hC,hu,hv,cone_oblique hg hc hd hc' hu hv hB hC _,
    cone_flat hw hd hc hc' hu hv⟩

#print axioms path_leading
#print axioms path_generator
#print axioms cone_flat
#print axioms build_comparison
end Helmholtz.P1S5Flow
end
