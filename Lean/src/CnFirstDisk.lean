import CnSublevels

/-!
Appendix A, lines 2726–2736. The initial bounded domain is recovered
from the defining function and the traced circle. No formula for the
defining function away from that circle is needed.
-/
noncomputable section
open Set Filter
open scoped Topology Real
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {I : Set ℝ} {Y : Family} {φ : Levels} {t ρ : ℝ}

theorem Defining.inside_start (h : Defining I Y φ) (ht : t ∈ I) (hρ : 0 < ρ)
    (hi : ∀ u, ‖Y t u‖ = ρ) (x : Plane) (hx : φ t x ≤ 0) : ‖x‖ ≤ ρ := by
  have hp := h.radius ht (p := 0) hρ.le
    (fun u => by simpa only [sub_zero] using (hi u).le) x hx
  rwa [sub_zero] at hp

theorem Defining.zero_norm (h : Defining I Y φ) (ht : t ∈ I)
    (hi : ∀ u, ‖Y t u‖ = ρ) (x : Plane) (hx : φ t x = 0) : ‖x‖ = ρ := by
  obtain ⟨u,rfl⟩ := (h.trace t ht x).mp hx
  exact hi u

theorem open_inside_ball {D : Set Plane} {z : Plane}
    (h : ∀ y ∈ D, ‖y‖ ≤ ρ) (hp : 0 < ρ) (hz : z ∈ interior D) :
    ‖z‖ < ρ := by
  have hl := h _ (interior_subset hz)
  refine hl.lt_of_ne ?_
  intro he
  have hc : Continuous (fun s : ℝ => (1+s) • z) := by fun_prop
  have h₀ : (1+(0:ℝ)) • z ∈ interior D := by simpa using hz
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), (1+s) • z ∈ interior D :=
    hc.continuousAt.continuousWithinAt.eventually (isOpen_interior.mem_nhds h₀)
  obtain ⟨s,hs,hs'⟩ := (hu.and (self_mem_nhdsWithin :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi (0:ℝ))).exists
  have hpos : 0 < s := hs'
  have hn := h _ (interior_subset hs)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+s),he] at hn
  nlinarith

theorem chord_strict {z x : Plane} (hz : ‖z‖ < ρ) (hx : ‖x‖ ≤ ρ)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : ‖(1-s) • z + s • x‖ < ρ := by
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hs'),abs_of_nonneg hs]
  linarith [mul_lt_mul_of_pos_left hz (sub_pos.mpr hs'),mul_le_mul_of_nonneg_left hx hs]

theorem Defining.initial_disk (h : Defining I Y φ) (ht : t ∈ I) (hρ : 0 < ρ)
    (hi : ∀ u, ‖Y t u‖ = ρ) :
    slice φ t = Metric.closedBall (0:Plane) ρ := by
  have hu (x) (hx : x ∈ slice φ t) : ‖x‖ ≤ ρ := h.inside_start ht hρ hi x hx
  have he : φ t (Y t 0) = 0 := (h.trace t ht _).mpr ⟨0,rfl⟩
  obtain ⟨z,hz⟩ := (h.two_sides ht he).1
  have hz' := open_inside_ball hu hρ ((h.interior_iff ht).mpr hz)
  ext x
  rw [Metric.mem_closedBall,dist_zero_right]
  refine ⟨hu x,?_⟩
  intro hx
  change φ t x ≤ 0
  by_contra! hp
  let Y₀ := fun s : ℝ => (1-s) • z + s • x
  let f := fun s : ℝ => φ t (Y₀ s)
  have hf : Continuous f := (h.space t ht).comp (by unfold Y₀; fun_prop)
  have h₀ : f 0 < 0 := by simpa [f,Y₀] using hz
  have h₁ : 0 < f 1 := by simpa [f,Y₀] using hp
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨h₀.le,h₁.le⟩)
  have hs₁ : s < 1 := hs.2.lt_of_ne (fun h => h₁.ne' (h ▸ hs'))
  have hnorm := h.zero_norm ht hi (Y₀ s) hs'
  exact (chord_strict hz' hx hs.1 hs₁).ne hnorm

theorem circle_jet (ρ u : ℝ) :
    deriv (circle ρ) u = pair (-(2*π)*circleY ρ u) ((2*π)*circleX ρ u) := by
  rw [(velocity ρ u).deriv]
  unfold circleX circleY
  congr 1 <;> ring

theorem circle_outward (ρ u : ℝ) :
    pair (-(deriv (circle ρ) u) 1) ((deriv (circle ρ) u) 0) =
      (-(2*π)) • circle ρ u := by
  rw [circle_jet]
  ext i
  fin_cases i <;> simp [circle,pair,basis] <;> ring

#print axioms Defining.inside_start
#print axioms Defining.zero_norm
#print axioms open_inside_ball
#print axioms chord_strict
#print axioms Defining.initial_disk
#print axioms circle_jet
#print axioms circle_outward

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
