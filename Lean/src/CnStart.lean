import CnMotion

/-!
Appendix A. The initial data for the surface theorem are verified
using the actual trigonometric circle. Embeddedness is proved on
the half-open fundamental interval, including its left endpoint.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {s t ρ C : ℝ} {m : Fn}

theorem circle_disjoint (hρ : 0 < ρ) (h₀ : s < t) (h₁ : t-s < 1) :
    circle ρ s ≠ circle ρ t := by
  intro he
  have hx : Real.cos (2*π*s) = Real.cos (2*π*t) := by
    have hd := congrArg (fun z : Plane => z 0) he
    apply mul_left_cancel₀ hρ.ne'
    simpa [circle,pair,circleX,circleY,basis] using hd
  have hy : Real.sin (2*π*s) = Real.sin (2*π*t) := by
    have hd := congrArg (fun z : Plane => z 1) he
    apply mul_left_cancel₀ hρ.ne'
    simpa [circle,pair,circleX,circleY,basis] using hd
  let a := π*(t-s)
  have hp : 0 < a := mul_pos Real.pi_pos (sub_pos.mpr h₀)
  have hq : a < π := mul_lt_of_lt_one_right Real.pi_pos h₁
  have hr := Real.sin_pos_of_pos_of_lt_pi hp hq
  have hc : Real.cos (2*a) = 1 := by
    rw [show 2*a = 2*π*t-2*π*s by unfold a; ring,Real.cos_sub,hx,hy]
    nlinarith [Real.sin_sq_add_cos_sq (2*π*t)]
  rw [Real.cos_two_mul] at hc
  nlinarith [Real.sin_sq_add_cos_sq a,sq_pos_of_pos hr]

theorem circle_embedded (hρ : 0 < ρ) : Embedded (circle ρ) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold circle circleX circleY pair
    fun_prop
  · intro u
    rw [circle,circle,circleX,circleX,circleY,circleY,
      show 2*π*(u+1) = 2*π*u+2*π by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]
  · intro u
    rw [velocity_norm hρ]
    positivity
  · intro u hu v hv he
    rcases lt_trichotomy u v with h | h | h
    · exact (circle_disjoint hρ h (by linarith [hu.1,hv.2]) he).elim
    · exact h
    · exact (circle_disjoint hρ h (by linarith [hu.2,hv.1]) he.symm).elim

theorem circle_length (hm : Coefficient m C) (hf : flatOutside m ρ)
    (hρ : 0 < ρ) (u : ℝ) :
    m (circle ρ u)*‖deriv (circle ρ) u‖^2 = (2*(π*ρ))^2 := by
  rw [(boundary_flat hm hf hρ (circle_norm hρ u)).1,velocity_norm hρ]
  ring

theorem surface_start (hT : SurfaceTheorem) (hD : SignedCollar)
    (hm : Coefficient m C) (hs : ContDiff ℝ ∞ m) (hf : flatOutside m ρ) (hρ : 0 < ρ) :
    ∃ (I : Set ℝ) (Y : Family) (P : ℝ → ℝ) (φ : Levels), Running I ∧
      Y 0 = circle ρ ∧ P 0 = π*ρ ∧ Classical I Y ∧ ShorteningLaw m I Y P ∧
      Maximal I Y ∧ Defining I Y φ := by
  have hl : 0 < π*ρ := by positivity
  have h₀ := circle_length hm hf hρ
  obtain ⟨I,Y,P,hI,hY,hy,hp,hM⟩ := hT m hs hm.pos ⟨ρ,hf⟩ _ (circle_embedded hρ) _ hl h₀
  obtain ⟨φ,hd⟩ := hD I Y hI hy
  have he := hp.initial hI.start hl (fun u => by rw [hY]; exact h₀ u)
  exact ⟨I,Y,P,φ,hI,hY,he,hy,hp,hM,hd⟩

#print axioms circle_disjoint
#print axioms circle_embedded
#print axioms circle_length
#print axioms surface_start

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
