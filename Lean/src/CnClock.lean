import CnStart

/-!
Appendix A, lines 2726–2738. Curvature positivity gives strict
inward motion before any uniform spatial bound on the evolving
curves is available. Containment then gives the uniform lifetime
bound. The nontrapping condition is not passed to the classical
curve-shortening theorem.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {m : Fn} {I : Set ℝ} {φ : Levels} {P : ℝ → ℝ} {Y : Family} {C ρ t : ℝ}

def HasCharts (m : Fn) (ρ : ℝ) (I : Set ℝ) (P : ℝ → ℝ) (Y : Family) :=
  ∀ t ∈ I, 0 < t → ∃ a k K, AngleStrip m ρ P (coordinates P Y) t a k K

theorem region_at_time (h : Defining I Y φ) (ht : t ∈ I) :
    ∃ B : ℝ, ∀ u, ‖Y t u‖ ≤ B := by
  have hx (u : ℝ) : Y t u ∈ slice φ t := ((h.trace _ ht _).mpr ⟨u,rfl⟩).le
  obtain ⟨p,_,hp⟩ := (h.compact t ht).exists_isMaxOn ⟨_,hx 0⟩ continuous_norm.continuousOn
  exact ⟨‖p‖,fun u => hp (hx u)⟩

theorem positive_wedge (hm : Coefficient m C) (hf : flatOutside m ρ) (hρ : 0 < ρ)
    (hI : Running I) (h : Classical I Y) (g : ShorteningLaw m I Y P)
    (hd : Defining I Y φ) (hc : HasCharts m ρ I P Y) : Forward I Y := by
  intro t ht ht' u
  obtain ⟨B,hB⟩ := region_at_time hd ht
  have hj := coordinate_motion hm h g ht (hI.positive t ht ht') hB
  obtain ⟨a,k,K,hs⟩ := hc t ht ht'
  have hk := (hs.to_slab hm hf hρ).1.positive ht' u
  obtain ⟨θ,hθ,_⟩ := hs.charts t ⟨ht',le_rfl⟩ u
  have hjac := actual_determinant hj hθ.here hm
  have hp := g.positive t ht
  rw [material_vector hm hp,coordinates_at _ hp,coordinates_at _ hp] at hjac
  refine ⟨_,h.speed ht u,?_⟩
  have hl : 0 < m (Y t u)*wedge (tangent Y t u) (velocityAt Y t u) := by
    rw [hjac]
    positivity
  exact pos_of_mul_pos_right hl (hm.pos (Y t u)).le

theorem compact_one (m : Fn) : compactC1 ({m} : Set Fn) := by
  intro f hf
  refine ⟨m,rfl,id,strictMono_id,?_⟩
  intro ε he
  refine Eventually.of_forall (fun j => ?_)
  change C1Close (f j) m ε
  rw [show f j = m from hf j]
  exact close_self m he

theorem excludes_immortal (hm : Coefficient m C) (hf : flatOutside m ρ)
    (hl : leaves m ρ) (hρ : 0 < ρ) (h : Classical (Ici 0) Y)
    (g : ShorteningLaw m (Ici 0) Y P) (hs : P 0 = π*ρ)
    (hb : ∀ t ∈ Ici 0, ∀ u, ‖Y t u‖ ≤ ρ) : False := by
  have hM : ∀ n ∈ ({m} : Set Fn), Coefficient n C :=
    fun n hn => (show n = m from hn).symm ▸ hm
  have hF : ∀ n ∈ ({m} : Set Fn), flatOutside n ρ :=
    fun n hn => (show n = m from hn).symm ▸ hf
  have hL : ∀ n ∈ ({m} : Set Fn), leaves n ρ :=
    fun n hn => (show n = m from hn).symm ▸ hl
  obtain ⟨T,hT,hu⟩ := uniform_life (compact_one m) hM hF hL hm.cp
    (by positivity : 0 < π*ρ)
  have hx : SmoothOn m ρ (T+1) P (coordinates P Y)
      (coordinates P (momentum m P Y)) := by
    refine ⟨fun t ht => (g.smooth t ht.1).continuousAt.continuousWithinAt,?_⟩
    intro t ht
    exact ⟨_,_,_,coordinate_motion hm h g ht.1.le (Ici_mem_nhds ht.1) (hb _ ht.1.le)⟩
  have he := hu m (mem_singleton _) (T+1) P _ _ (by positivity)
    (g.positive 0 (by simp)).le hs.le hx
  linarith

theorem select_terminal (hm : Coefficient m C) (hf : flatOutside m ρ)
    (hl : leaves m ρ) (hρ : 0 < ρ) (hI : Running I) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ)
    (hD : Defining I Y φ) (hc : HasCharts m ρ I P Y) (hM : Maximal I Y) :
    ∃ E : ℝ, 0 < E ∧ I = Ico 0 E ∧ Ordered I φ ∧ smallDiameter Y E ∧
      ∀ t ∈ I, ∀ u, ‖Y t u‖ ≤ ρ := by
  have ho := hD.nested hI h.immersed hY hρ (positive_wedge hm hf hρ hI h g hD hc)
  have hb (t : ℝ) (ht : t ∈ I) := hD.enclosed hI hY hρ ho ht
  rcases hM with he | ⟨E,hE,he,ht⟩
  · subst I
    exact (excludes_immortal hm hf hl hρ h g hP hb).elim
  · exact ⟨E,hE,he,ho,ht ⟨ρ,hb⟩,hb⟩

theorem circle_solution (hm : Coefficient m C) (hf : flatOutside m ρ)
    (hl : leaves m ρ) (hρ : 0 < ρ) (hI : Running I) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ)
    (hD : Defining I Y φ) (hc : HasCharts m ρ I P Y) (hM : Maximal I Y) :
    ∃ (D : Domains) (p : Plane) (E : ℝ), ShrinkingCircle m ρ D p E P
      (coordinates P Y) (coordinates P (momentum m P Y)) := by
  obtain ⟨E,hE,he,ho,ht,hb⟩ := select_terminal hm hf hl hρ hI h g hY hP hD hc hM
  subst I
  obtain ⟨p,hn⟩ := hD.terminal_domains ho ht hE
  have hz : 0 ∈ Ico 0 E := ⟨le_rfl,hE⟩
  have hsub : Ioo 0 E ⊆ Ico 0 E := fun _ h => ⟨h.1.le,h.2⟩
  refine ⟨_,p,E,?_,?_,?_,hn,?_,?_,?_,?_,?_⟩
  · rw [terminal_before _ _ hE]
    exact hD.initial_disk hz hρ (fun u => by rw [hY,circle_norm hρ])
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
  · exact fun t ht => (g.smooth t ht).continuousAt.continuousWithinAt
  · exact fun t ht => hc _ (hsub ht) ht.1

#print axioms region_at_time
#print axioms positive_wedge
#print axioms compact_one
#print axioms excludes_immortal
#print axioms select_terminal
#print axioms circle_solution

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
