import HourAExterior

/-!
The physical elliptic estimate. Two passes suffice for the gain
h² needed after the final pairing. This uses only a Lipschitz
bound on n together with one of the two stated coefficient priors.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set Filter FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled)
open Helmholtz.Concentration.Virial (Coefficient)
open Helmholtz.Concentration.LocalResolvent (equation lap)
open Helmholtz.Direct.Comparison (dx)
open scoped SchwartzMap

variable {f u φ : Function2} {n : Plane → ℝ} {A b B C D h k P : ℝ} {K J : 𝓢(Plane,ℂ)}

def Controlled (u φ : Function2) (A : ℝ) :=
  Size (φ*u) A ∧ (∀ x, ‖(φ*u) x‖ ≤ A) ∧ Size (lap φ*u) A ∧
    ∀ i : Fin 2, Size (dx i φ*u) A

def Nested : ℕ → Function2 → Function2 → ℝ → Prop
  | 0,u,φ,A => Controlled u φ A
  | i+1,u,φ,A => Controlled u φ A ∧ ∀ j, Nested i u (dx j φ) A

theorem Nested.weaken {i : ℕ} (H : Nested i u φ A) (ha : A ≤ B) : Nested i u φ B := by
  have haux {ψ : Function2} (h : Controlled u ψ A) : Controlled u ψ B :=
    ⟨h.1.enlarge ha,fun x => (h.2.1 x).trans ha,h.2.2.1.enlarge ha,
      fun j => (h.2.2.2 j).enlarge ha⟩
  induction i generalizing φ with
  | zero => exact haux H
  | succ i ih =>
    rw [Nested] at H ⊢
    exact ⟨haux H.1,fun j => ih (H.2 j)⟩

structure Experiment (n : Plane → ℝ) (u : Function2) (h k P C : ℝ) : Prop where
  coefficient : MediumBound n C
  wave : Continuous u
  solves : equation (1/k) n u 0
  freq : 0 < k
  small : 0 < h
  upper : h ≤ 1
  band : (h*k)^2 ≤ P

def firstPrice (K : 𝓢(Plane,ℂ)) (P C : ℝ) :=
  2*(P*commPrice K C + 1 + 4*crudePrice P C)

def finalPrice (K J : 𝓢(Plane,ℂ)) (P C D : ℝ) :=
  2*(P*(commPrice K C*firstPrice J P C+errorPrice J D)+1+4*firstPrice K P C)

theorem first_nn (K : 𝓢(Plane,ℂ)) (hp : 0 ≤ P) (hc : 0 ≤ C) : 0 ≤ firstPrice K P C := by
  have h₁ := comm_pos K hc
  have h₂ := crude_nn hp hc
  unfold firstPrice
  positivity

theorem final_nn (K J : 𝓢(Plane,ℂ)) (hp : 0 ≤ P) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    0 ≤ finalPrice K J P C D := by
  have h₁ := comm_pos K hc
  have h₂ := first_nn K hp hc
  have h₃ := first_nn J hp hc
  have h₄ := error_nn J hd
  unfold finalPrice
  positivity

namespace Experiment
variable (X : Experiment n u h k P C)
include X

theorem first_derivative (hk : FrequencyCut K B) (hb : 1 ≤ B)
    (ht : Test φ) (hc : Controlled u φ A) :
    Size (derivative K h (φ*u) 1) (crudePrice P C*A) := by
  exact (pde X.coefficient X.freq X.small X.wave X.solves ht).crude X.coefficient hk hb
    (sq_nonneg _) X.band X.small X.upper (ht.cut X.wave) ((ht.diff _).cut X.wave)
    ((ht.diff _).cut X.wave) (ht.laplacian.cut X.wave) hc.1 (hc.2.2.2 _) (hc.2.2.2 _) hc.2.2.1

theorem first_pass (hk : FrequencyCut K B) (hb : 1 ≤ B) (hB : 2*P*C ≤ B^2)
    (ht : Test φ) (hc : Nested 1 u φ A) :
    Size (derivative K h (φ*u) 2) (firstPrice K P C*h*A) := by
  have H := pde X.coefficient X.freq X.small X.wave X.solves ht
  simp only [Nested] at hc
  have hd (i : Fin 2) := X.first_derivative hk hb (ht.diff i) (hc.2 i)
  have hcomm := X.coefficient.commute K X.small (ht.cut X.wave) hc.1.1
  have hs := H.absorb X.coefficient hk hb hB (sq_nonneg _) X.band X.small
    (ht.cut X.wave) ((ht.diff 0).cut X.wave) ((ht.diff 1).cut X.wave)
    (ht.laplacian.cut X.wave) hc.1.2.2.1 (hd 0) (hd 1) hcomm
  refine hs.enlarge ?_
  unfold firstPrice
  have h₀ : h^2 ≤ h := by nlinarith [X.small,X.upper]
  linarith only [mul_le_mul_of_nonneg_right h₀ hc.1.1.nonneg]

theorem second_pass (hk : FrequencyCut K B) (hj : FrequencyCut J b) (hb : 1 ≤ b)
    (hB : 4*b ≤ B) (he : 2*P*C ≤ b^2)
    (hpar : ∀ z, J (-z) = J z) (hm : (∫ z, J z) = 1)
    (hd : 0 ≤ D) (hp : Coefficient n D ∨ Sobolev52 n D)
    (ht : Test φ) (hc : Nested 2 u φ A) :
    Size (derivative K h (φ*u) 2) (finalPrice K J P C D*h^2*A) := by
  have H := pde X.coefficient X.freq X.small X.wave X.solves ht
  have hB' : 1 ≤ B := by linarith
  have he' : 2*P*C ≤ B^2 := he.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have h₀ : Controlled u φ A := hc.1
  have h₁ : Nested 1 u φ A := ⟨h₀,fun j => (hc.2 j).1⟩
  have hs (i : Fin 2) := (lower_order hk hB' ((ht.diff i).cut X.wave)
    (X.first_pass hk hB' he' (ht.diff i) (hc.2 i))).1
  have hr := ht.cut X.wave
  have hq := lower_value hj hb hr (X.first_pass hj hb he ht h₁)
  have hcomm := double_commute X.coefficient hp hd X.small hj hk hb hB hpar hm hr h₀.1 h₀.2.1 hq
  have ht' := H.absorb X.coefficient hk hB' he' (sq_nonneg _) X.band X.small
    hr ((ht.diff 0).cut X.wave) ((ht.diff 1).cut X.wave)
    (ht.laplacian.cut X.wave) h₀.2.2.1 (hs 0) (hs 1) hcomm
  convert ht' using 1
  unfold finalPrice
  ring

end Experiment

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
