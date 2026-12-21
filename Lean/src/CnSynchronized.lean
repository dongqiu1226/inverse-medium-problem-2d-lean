import CnPhysicalStrip

/-!
Appendix A. Retain the equality of the extinction interval with the graphical time interval. This ensures that the fields used for turning and the nested disks refer to the very same flow.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {m : Fn} {I : Set ℝ} {Y : Family} {P : ℝ → ℝ}
variable {φ : Levels} {C ρ : ℝ}

theorem synchronized_circle (hm : Coefficient m C) (hf : flatOutside m ρ)
    (hl : leaves m ρ) (hρ : 0 < ρ) (hI : Running I) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ)
    (hD : Defining I Y φ) (hc : HasCharts m ρ I P Y) (hM : Maximal I Y) :
    ∃ (D : Domains) (p : Plane) (E : ℝ), I = Ico 0 E ∧ ShrinkingCircle m ρ D p E P
      (coordinates P Y) (coordinates P (momentum m P Y)) := by
  obtain ⟨E,hE,he,ho,ht,hb⟩ := select_terminal hm hf hl hρ hI h g hY hP hD hc hM
  subst I
  obtain ⟨p,hn⟩ := hD.terminal_domains ho ht hE
  have hz : 0 ∈ Ico 0 E := ⟨le_rfl,hE⟩
  have hsub : Ioo 0 E ⊆ Ico 0 E := fun _ h ↦ ⟨h.1.le,h.2⟩
  refine ⟨_,p,E,rfl,?_,?_,?_,hn,?_,?_,?_,?_,?_⟩
  · rw [terminal_before _ _ hE]
    exact hD.initial_disk hz hρ (fun u ↦ by rw [hY,circle_norm hρ])
  · intro u
    rw [coordinates_at _ (g.positive _ hz),hY]
  · rw [hP,length_initial hm hf hρ]
  · intro t ht
    rw [terminal_before _ _ ht.2,hD.boundary (hsub ht),point_set _ (g.positive _ (hsub ht))]
  · intro t ht
    exact coordinate_smooth h g (hsub ht) (hI.positive _ (hsub ht) ht.1)
  · intro t ht
    exact ⟨_,_,_,coordinate_motion hm h g (hsub ht)
      (hI.positive _ (hsub ht) ht.1) (hb t (hsub ht))⟩
  · exact fun t ht ↦ (g.smooth t ht).continuousAt.continuousWithinAt
  · exact fun t ht ↦ hc _ (hsub ht) ht.1

theorem smooth_shrink (hT : SurfaceTheorem) (hD : SignedCollar)
    (hs : ContDiff ℝ ∞ m) (hc : Coefficient m C) (hf : flatOutside m ρ)
    (hl : leaves m ρ) (hρ : 0 < ρ) :
    ∃ (D : Domains) (z : Plane) (E : ℝ) (P : ℝ → ℝ) (Y : Family),
      Classical (Ico 0 E) Y ∧ ShorteningLaw m (Ico 0 E) Y P ∧
      Y 0 = circle ρ ∧ P 0 = π*ρ ∧
      ShrinkingCircle m ρ D z E P (coordinates P Y) (coordinates P (momentum m P Y)) := by
  obtain ⟨J,X,Q,ψ,hJ,hX,hQ,h,g,hM,hd⟩ := surface_start hT hD hc hs hf hρ
  have ha := angle_strips hs hc hf hρ hJ h g hX hQ
  obtain ⟨A,z,E,he,hh⟩ := synchronized_circle hc hf hl hρ hJ h g hX hQ hd ha hM
  subst J
  exact ⟨A,z,E,Q,X,h,g,hX,hQ,hh⟩

#print axioms synchronized_circle
#print axioms smooth_shrink

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
