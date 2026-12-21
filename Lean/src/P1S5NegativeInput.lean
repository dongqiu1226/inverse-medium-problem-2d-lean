import P1S5GradPair
import P1S5SpatialDatum
import P1S5Reality
import P1S5Velocity

/-!
Class C. Lemma 5.9, source/main.tex 3050–3067, 3102–3112.
Use the actual negative projection through exactly J orders. The
slot at index J is set to zero, so the last unused spatial
derivative of the next coefficient is never assumed.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

open Helmholtz.P1S5Cone
variable {G : Plane → ℂ} {κ h m B c : ℝ} {J n q D : ℕ} {F : Family}
    {U : ListField} {z : Plane}

def inputJet (U : ListField) (h : ℝ) (J : ℕ) : JetField :=
  fun u => lowerJet (U h u) J

theorem datum_regular (hg : ConeDecay G c D) (hd : 2*(3*J+2)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (κ m : ℝ) :
    GReg z (datum G κ h m) J ∧ InterceptLaw z (datum G κ h m) J := by
  refine ⟨⟨datum_spatial hg (by omega) hh hz κ m,?_⟩,?_⟩
  · filter_upwards [unit_event hz] with u hu
    exact datum_chain hg (by omega) κ m hh hu
  intro k hk v t
  exact ((datum_gradient hg (k:=k) (l:=0) (by omega) hh hz κ m).2 v t).trans
    (raw_zero _ k v t)

theorem Built.input_regular (hu : Built G κ m B J F U) (hf : MapsSpatial F)
    (ha : SData z (datum G κ h m) (3*J)) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) :
    JReg z (inputJet U h J) J := by
  constructor
  · intro n r hn
    by_cases hl : n < J
    · simp only [inputJet,lowerJet,hl,if_true]
      exact (hu.spatial_sign hz hh ha hf hl (q:=r) (by unfold retained;omega) false).1.neg
    simp only [inputJet,lowerJet,hl,if_false]
    exact Spatial.fixed z 0
  filter_upwards [unit_event hz] with u hy
  intro n r hn t
  have hl : n < J := by omega
  have hs := ((hu h hh u hy).2 n hl).1
  simp only [inputJet,lowerJet,hl,if_true]
  exact ((hs r (by unfold retained;omega)).angle
    (hs (r+1) (by unfold retained;omega)) false t).neg

theorem Built.input_match (hu : Built G κ m B J F U) (hh : h ∈ Ioc 0 1)
    (hz : ‖z‖ ≤ 1) (θ : ℝ) :
    Match J (inputJet U h J z θ) (jet (negative U h) z θ) := by
  intro n hn q hq
  simp only [inputJet,lowerJet,hn,if_true,jet,hu.negative_derivative hh hz hn hq]

theorem Built.output_match (hu : Built G κ m B J F U) (he : Equivariant F)
    (hl : Local F) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (θ : ℝ) :
    Match J (F (datum G κ h m z θ) (inputJet U h J z θ)) (jet (phase U h) z θ) :=
  ((hu.input_match hh hz θ).map hl _).trans (hu.solution he hl hh hz θ)

theorem Built.spatial_positive (hu : Built G κ m B J F U) (hf : MapsSpatial F)
    (ha : SData z (datum G κ h m) (3*J)) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1)
    (hn : n < J) (v : Plane) :
    Spatial z (phase U h (n+1)) ∧ Signed true (Dx z v (phase U h (n+1))) := by
  obtain ⟨hs,hd⟩ := hu.spatial_sign hz hh ha hf hn (q:=0) (by omega) true
  refine ⟨hs,?_⟩
  change Signed true (Dx z v (fun u => asReal (project true (U h u n 0))))
  rw [hd]
  exact Signed.projected _ _

#print axioms datum_regular
#print axioms Built.input_regular
#print axioms Built.input_match
#print axioms Built.output_match
#print axioms Built.spatial_positive
end Helmholtz.P1S5Flow
end
