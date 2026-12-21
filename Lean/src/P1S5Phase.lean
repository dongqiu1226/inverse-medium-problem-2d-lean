import P1S5Built

/-!
Class C. Lemma 5.9, source/main.tex 3050–3058, 3092–3104, 3197–3205.
Project the recursively constructed waves. These functions have the
zeroth phase and angular period required by the travel-time argument.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

def phase (U : ListField) (h : ℝ) : PhaseJet
  | 0, z, θ => (inner ℝ z (direction θ) : ℂ)
  | j+1, z, θ => asReal (project true (U h z j 0)) θ

def negative (U : ListField) (h : ℝ) : PhaseJet
  | 0, z, θ => (inner ℝ z (direction θ) : ℂ)
  | j+1, z, θ => -asReal (project false (U h z j 0)) θ

variable {G : Plane → ℂ} {J j q D : ℕ} {h c κ m B C : ℝ} {z : Plane}
    {F : Family} {U : ListField}

theorem phase_periodic (U : ListField) (h : ℝ) (j : ℕ) (z : Plane) :
    Function.Periodic (phase U h j z) (2*π) := by
  cases j with
  | zero =>
    intro θ
    simp only [phase,direction,cos_add_two_pi,sin_add_two_pi]
  | succ j => exact asReal_periodic _

theorem Built.correct (hu : Built G κ m B J F U)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hj : j < J) :
    Correction J h (((j+1:ℕ):ℝ)*(m-5/2)+2) (B*gain J h z) (phase U h (j+1) z) := by
  obtain ⟨hs,hb⟩ := (hu h hh z hz).2 j hj
  refine ⟨U h z j,fun q hq => hs q (by unfold retained; omega),?_,rfl⟩
  intro q hq
  have he := hb q (by unfold retained; omega)
  simpa [weight] using he

theorem enlarge {p : ℝ} {f : ℝ → ℂ} (hh : 0 < h) (hbc : B ≤ C)
    (hf : Correction J h p B f) : Correction J h p C f := by
  obtain ⟨w,hs,hb,he⟩ := hf
  refine ⟨w,hs,?_,he⟩
  intro q hq
  exact (hb q hq).trans (mul_le_mul_of_nonneg_right hbc (by positivity))

theorem Built.projected (hu : Built G κ m B J F U) (hb : 0 ≤ B) (hbc : B ≤ C)
    (hj : j < J) : ProjectionData (phase U) J (j+1) 1
      (((j+1:ℕ):ℝ)*(m-5/2)+2) C := by
  intro h hh z hz
  have hh' : h ∈ Ioc 0 1 := ⟨hh.1,hh.2.le⟩
  have hf := hu.correct hh' (by linarith : ‖z‖ ≤ 1) hj
  refine ⟨enlarge hh.1 ((mul_le_of_le_one_right hb (gain_mem J hh' z).2).trans hbc) hf,?_⟩
  intro he
  rw [gain,if_pos he] at hf
  have hp := hh.1
  exact enlarge hp (mul_le_mul_of_nonneg_right hbc (by positivity)) hf

theorem Built.positive_derivative (hu : Built G κ m B J F U)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hj : j < J)
    (hq : q ≤ retained J j) :
    iteratedDeriv q (phase U h (j+1) z) = asReal (project true (U h z j q)) :=
  ((hu h hh z hz).2 j hj).1.derivative true hq

theorem Built.negative_derivative (hu : Built G κ m B J F U)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hj : j < J)
    (hq : q ≤ retained J j) :
    iteratedDeriv q (negative U h (j+1) z) =
      fun θ => -asReal (project false (U h z j q)) θ := by
  change iteratedDeriv q (fun θ => -asReal (project false (U h z j 0)) θ) = _
  funext θ
  rw [iteratedDeriv_fun_neg,((hu h hh z hz).2 j hj).1.derivative false hq]

#print axioms phase_periodic
#print axioms Built.correct
#print axioms enlarge
#print axioms Built.projected
#print axioms Built.positive_derivative
#print axioms Built.negative_derivative
end Helmholtz.P1S5Flow
end
