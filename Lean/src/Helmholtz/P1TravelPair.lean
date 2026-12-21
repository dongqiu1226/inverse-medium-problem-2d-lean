import Helmholtz.P1TravelEntry

/-!
Class C, source/main.tex 3160–3218.
Obtain a single uniform constant from two instances of Lemma B.2 and
the angular hypotheses in the two regions. No assumption on the size of
a gap between critical values or between true distances.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open Helmholtz.Concentration Helmholtz.P1JetBound Helmholtz.P1Flow Set
set_option maxHeartbeats 1250000

variable {J : ℕ} {G : Set Plane} {ρ α m : ℝ} {Φ Ψ : ℝ → PhaseJet} {μ ν : ℝ → MetricJet}

def endpointJet (Φ : ℝ → PhaseJet) (h : ℝ) (z : Pair) (i k : ℕ) :=
  table (Φ h) (start z) (finish z) z.1 i k

def Oblique (J : ℕ) (G : Set Plane) (ρ α : ℝ) (Φ Ψ : ℝ → PhaseJet) :=
  ∀ i, 1 ≤ i → i ≤ J → ∀ k ≤ J+1, ∃ C : ℝ, 0 ≤ C ∧
    ∀ h ∈ Ioo 0 ρ, ∀ z ∈ safe G h, 1/8 ≤ |Real.sin z.1| →
      let B := C * h ^ ((i:ℝ)*α+2-k);
      ‖endpointJet Φ h z i k‖ ≤ B ∧ ‖endpointJet Ψ h z i k‖ ≤ B ∧
      ‖endpointJet Φ h z i k - endpointJet Ψ h z i k‖ ≤ B * h^((J:ℝ)+2)

def Flat (J : ℕ) (G : Set Plane) (ρ : ℝ) (Φ Ψ : ℝ → PhaseJet) :=
  ∀ h ∈ Ioo 0 ρ, ∀ z ∈ safe G h, |Real.sin z.1| < 1/8 →
    ∃ U : ℝ → PhaseJet, GeneratorFlow J U (start z) (finish z) z.1 ∧
      SameJets J (U 1) (Φ h) (start z) (finish z) z.1 ∧
      SameJets J (U 0) (Ψ h) (start z) (finish z) z.1

theorem oblique_angles {t : ℝ} (ht : t ≤ ρ) (h : Oblique J G ρ α Φ Ψ) :
    AngularEstimates ((localFrame G t).restrict (steep (localFrame G t))) J
      (fun w => Φ w.val.val.1) (fun w => Ψ w.val.val.1) α := by
  intro i hi hi' k hk
  obtain ⟨C,hC,hb⟩ := h i hi hi' k hk
  refine ⟨C,hC,fun w => ?_⟩
  have he : ‖((localFrame G t).restrict (steep (localFrame G t))).H w‖ = w.val.val.1 :=
    height w.val
  rw [he]
  exact hb _ ⟨w.val.property.1.1,w.val.property.1.2.trans_le ht⟩ _
    w.val.property.2 w.property

def PairSeries (J : ℕ) (μ ν : MetricJet) (z : Pair) (h C : ℝ) :=
  InnerTail J μ z h C ∧ InnerTail J ν z h C ∧
  ∀ j ≤ J,
    |distanceCoeff (innerDistance J μ z) j - distanceCoeff (innerDistance J ν z) j| ≤
      C * h^((J:ℝ)+2)

theorem pair_series (hr : 0 < ρ) (ha : 0 ≤ α)
    (ht : TravelInput J m μ Φ) (ht' : TravelInput J m ν Ψ)
    (hb : TravelConclusion J μ Φ) (hb' : TravelConclusion J ν Ψ)
    (ho : Oblique J G ρ α Φ Ψ) (hf : Flat J G ρ Φ Ψ) :
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧ t ≤ 1 ∧
      ∀ h ∈ Ioo 0 t, ∀ z ∈ safe G h, PairSeries J (μ h) (ν h) z h C := by
  obtain ⟨A,r,hA,hR,hd⟩ := entry_of_travel ht hb
  obtain ⟨B,s,hB,hs,he⟩ := entry_of_travel ht' hb'
  let t := min (min r s) (min ρ 1)
  have hp : 0 < t := by unfold t; positivity
  have tr : t ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have ts : t ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have tρ : t ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have t₁ : t ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ (w : Sample G t) := hd w.val.1
    ⟨w.property.1.1,w.property.1.2.trans_le tr⟩ w.val.2 w.property.2.1
  have h₂ (w : Sample G t) := he w.val.1
    ⟨w.property.1.1,w.property.1.2.trans_le ts⟩ w.val.2 w.property.2.1
  obtain ⟨C,hC,h⟩ := all_chords (F := localFrame G t)
    (L := fun w => ‖finish w.val.2 - start w.val.2‖)
    (d := fun w => innerDistance J (μ w.val.1) w.val.2)
    (e := fun w => innerDistance J (ν w.val.1) w.val.2)
    (Φ := fun w => Φ w.val.1) (Ψ := fun w => Ψ w.val.1) ha
    (fun w => (height w).le.trans (w.property.1.2.le.trans t₁))
    (fun _ => rfl) (fun w => (chord_direction w.property.2.1).2)
    (fun w => (h₁ w).1.1) (fun w => (h₂ w).1.1)
    (fun w => (h₁ w).1.2) (fun w => (h₂ w).1.2)
    (oblique_angles tρ ho)
    (fun w => hf _ ⟨w.property.1.1,w.property.1.2.trans_le tρ⟩ _ w.property.2)
  refine ⟨A+B+C,t,by positivity,hp,t₁,?_⟩
  intro x hx z hz
  let w : Sample G t := ⟨(x,z),hx,hz⟩
  have hx' := hx.1
  refine ⟨(h₁ w).2.trans (mul_le_mul_of_nonneg_right
      (show A ≤ A+B+C by linarith) (show 0 ≤ x^(J+1) by positivity)),
    (h₂ w).2.trans (mul_le_mul_of_nonneg_right
      (show B ≤ A+B+C by linarith) (show 0 ≤ x^(J+1) by positivity)),?_⟩
  intro j hj
  have hc := h w j hj
  rw [height] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (show C ≤ A+B+C by linarith)
    (show 0 ≤ x^((J:ℝ)+2) by positivity))

#print axioms oblique_angles
#print axioms pair_series
end Helmholtz.P1ChordArea
end
