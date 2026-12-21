import Helmholtz.P1Branches
import Helmholtz.P1ChordGeometry

/-!
Class C. Lemma 5.9, source/main.tex 3160–3218.
Apply the actual output of Lemma B.2 on the disk of radius 1/3 to
the chord coordinates. Both conclusions are used, with c₀ = 1/2.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open Helmholtz.Concentration Helmholtz.P1JetBound Set Metric
set_option maxHeartbeats 1100000

def innerDistance (J : ℕ) (μ : MetricJet) (z : Pair) := diskDistance μ J (start z) (finish z)

def Entry (J : ℕ) (μ : MetricJet) (Φ : PhaseJet) (z : Pair) :=
  (fun u => Φ 0 (finish z) u - Φ 0 (start z) u) = lead ‖finish z-start z‖ z.1 ∧
  ∃ a, (∀ j ≤ J, substituted Φ J (start z) (finish z) z.1 a 1 j = 0) ∧
    ∀ j ≤ J, substituted Φ J (start z) (finish z) z.1 a 0 j =
      (distanceCoeff (innerDistance J μ z) j : ℂ)

def InnerTail (J : ℕ) (μ : MetricJet) (z : Pair) (h C : ℝ) :=
  |innerDistance J μ z 1 - ∑ j ∈ Finset.range (J+1), distanceCoeff (innerDistance J μ z) j|
    ≤ C * h^(J+1)

theorem entry_of_travel {J : ℕ} {m : ℝ} {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}
    (ht : TravelInput J m μ Φ) (hb : TravelConclusion J μ Φ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ h ∈ Ioo 0 ρ, ∀ z ∈ valid,
      Entry J (μ h) (Φ h) z ∧ InnerTail J (μ h) z h C := by
  obtain ⟨_,_,_,r,_,hr,he⟩ := ht
  obtain ⟨⟨R,hR,ha⟩,hc⟩ := hb
  obtain ⟨C,t,hC,ht,hb⟩ := hc (1/2) (by norm_num)
  refine ⟨C,min r (min R t),hC,by positivity,?_⟩
  intro h hh z hz
  obtain ⟨hr',hR',ht'⟩ := (show h < r ∧ h < R ∧ h < t by simpa only [lt_min_iff] using hh.2)
  obtain ⟨hz₁,hz₂⟩ := chord_endpoints hz
  obtain ⟨hdir,hl,_⟩ := chord_direction hz
  have hne : start z ≠ finish z := by
    intro hu
    rw [hu,sub_self,norm_zero] at hl
    norm_num at hl
  obtain ⟨_,hs⟩ := ha h ⟨hh.1,hR'⟩ (start z) hz₁ (finish z) hz₂ hne z.1 hdir
  refine ⟨⟨?_,hs⟩,hb h ⟨hh.1,ht'⟩ (start z) hz₁ (finish z) hz₂ hl⟩
  have hbase := (he h ⟨hh.1,hr'⟩).2.1
  have hsub : closedBall (0:Plane) (1/3) ⊆ ball (0:Plane) (1/2) :=
    Metric.closedBall_subset_ball (by norm_num)
  funext u
  have hv := chord_cosine (start z) (finish z) z.1 1 u hdir
  rw [show chord (start z) (finish z) 1 = finish z by simp [chord],one_mul] at hv
  rw [hbase _ (hsub hz₂),hbase _ (hsub hz₁),← Complex.ofReal_sub,hv]
  rfl

def safe (G : Set Plane) (h : ℝ) := valid \ actualBad h (coordinates ⁻¹' G)
abbrev Sample (G : Set Plane) (ρ : ℝ) :=
  {w : ℝ × Pair // w.1 ∈ Ioo 0 ρ ∧ w.2 ∈ safe G w.1}

def localFrame (G : Set Plane) (ρ : ℝ) : Frame (Sample G ρ) where
  z w := start w.val.2
  z' w := finish w.val.2
  θ w := w.val.2.1
  H w := (w.val.1:ℂ)
  L w := (‖finish w.val.2 - start w.val.2‖:ℂ)
  ne w := Complex.ofReal_ne_zero.mpr w.property.1.1.ne'
  inv w := Complex.ofReal_ne_zero.mpr
    (lt_of_lt_of_le (by norm_num) (chord_direction w.property.2.1).2.1).ne'

theorem height {G : Set Plane} {ρ : ℝ} (w : Sample G ρ) :
    ‖(localFrame G ρ).H w‖ = w.val.1 := by
  change ‖(w.val.1:ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.property.1.1]

#print axioms entry_of_travel
#print axioms height
end Helmholtz.P1ChordArea
end
