import P1S5PhysicalPair
import Helmholtz.P1Truncate

/-!
The medium construction for 5.9, separated from all geodesic hypotheses.
The norm gaps are simultaneous for every sufficiently small h. The order
of the underlying jet can be chosen arbitrarily high before h is selected.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Data Helmholtz.P1Stretch Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
set_option maxHeartbeats 1400000

variable {l : ℕ} {β ε : ℝ}

theorem physical_pairs_unconditional (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β)
    (hv : β ≤ 1) (he : 0 < ε) :
    let m := (l:ℝ)+β
    ∃ c C ρ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ρ ∧
      ∀ h ∈ Ioo 0 ρ, ∃ u ∈ smallClass l β ε, ∃ v ∈ smallClass l β ε,
        max (twoSize u) (twoSize v) ≤ C*h^(m-2) ∧
        c*h^m ≤ uniformError u v ∧ c*h^(m+1/2) ≤ energyError u v := by
  let J := l+1
  let r := J+6
  let D := 9*(J+3)+20
  obtain ⟨P,G,U,V,k,C,ρ,hw,hk,hC,hρ,_,_,_,_,_,ha⟩ :=
    actual_media (c:=1/64) (r:=r) (D:=D) (J:=J) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hm hb hv he
  obtain ⟨c,s,hc,hs,hsz⟩ := corrected_sizes (by norm_num : (1:ℝ)/64 < 1/32)
    hw hm hk hC.le (J-1)
  refine ⟨c,C,min ρ s,hc,hC,lt_min hρ hs,?_⟩
  intro h hh
  obtain ⟨hhρ,hhs⟩ := lt_min_iff.mp hh.2
  obtain ⟨u,hu,v,hv',hu',hv'',_,_,hU,hV,_,hT⟩ := ha h ⟨hh.1,hhρ⟩
  exact ⟨u,hu,v,hv',hT,hsz h hh.1 hhs u v _ _ hu' hv'' hU hV⟩

theorem smallClass_distinct (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β)
    (hv : β ≤ 1) (he : 0 < ε) :
    ∃ u ∈ smallClass l β ε, ∃ v ∈ smallClass l β ε,
      u ≠ v ∧ 0 < uniformError u v ∧ 0 < energyError u v := by
  obtain ⟨c,_,ρ,hc,_,hρ,ha⟩ := physical_pairs_unconditional hm hb hv he
  have hh := half_pos hρ
  obtain ⟨u,hu,v,hv',_,hi,hj⟩ := ha (ρ/2) ⟨hh,half_lt_self hρ⟩
  have h1 : 0 < uniformError u v := lt_of_lt_of_le (by positivity) hi
  have h2 : 0 < energyError u v := lt_of_lt_of_le (by positivity) hj
  refine ⟨u,hu,v,hv',?_,h1,h2⟩
  rintro rfl
  simp [uniformError] at h1

#print axioms physical_pairs_unconditional
#print axioms smallClass_distinct
end Helmholtz.P1S5Flow
end
