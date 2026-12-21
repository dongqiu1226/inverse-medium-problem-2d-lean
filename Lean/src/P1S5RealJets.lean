import P1S5Terms
import Helmholtz.P1S5Costs

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3072–3081.
Actual mixed derivatives of the generator at p₀. The constants are
uniform in h, z and θ, including the directions with cos θ = 0.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
open Helmholtz.P1S5Flow
set_option maxHeartbeats 1450000

def component (G : Plane → ℂ) (κ h m : ℝ) (z : Plane) (θ : ℝ) (k l : ℕ) :=
  iteratedDeriv l (atPoint (generator G κ h m) k z) θ

variable {B m c : ℝ} {k l r D : ℕ} {G : Plane → ℂ}

theorem represent (hG : ContDiff ℝ D G) (hR : Radius G D B) (hB : 0 ≤ B)
    (hs : 1+2*(k+l) ≤ D) :
    ∃ f : Shape, Grade G (k+l) f ∧ ∀ κ m : ℝ, ∀ h ∈ Ioc 0 1,
      ∀ z : Plane, ‖z‖ ≤ 1 → ∀ θ, component G κ h m z θ k l =
        (Complex.I * ((κ*h^m:ℝ):ℂ))*f h z θ := by
  induction l with
  | zero =>
    refine ⟨_,Grade.term (v:=fun _ => upVec k) (d:=k) (a:=k+1) (b:=0)
      (by omega) (by omega) (by omega) (fun _ _ _ => up_norm),?_⟩
    intro κ m h hh z hz θ
    simp only [component,iteratedDeriv_zero,atPoint,p_jet hG (by omega : k ≤ D),
      mono,graph,radial,pow_zero,mul_one]
    by_cases hc : cos θ = 0
    · simp [hc,secant]
    simp [hc]
  | succ l ih =>
    obtain ⟨f,hf,he⟩ := ih (by omega)
    obtain ⟨g,hg,hd⟩ := hf.next hG hR hB (by omega)
    refine ⟨g,hg,?_⟩
    intro κ m h hh z hz θ
    have hu : iteratedDeriv l (atPoint (generator G κ h m) k z) =
        fun θ => (Complex.I * ((κ*h^m:ℝ):ℂ))*f h z θ := funext (he κ m h hh z hz)
    unfold component
    rw [iteratedDeriv_succ,hu]
    exact ((hd h hh z hz θ).const_mul _).deriv

theorem component_deriv (hG : ContDiff ℝ D G) (hR : Radius G D B) (hB : 0 ≤ B)
    (hs : 1+2*(k+l)+2 ≤ D) (κ m : ℝ) {h : ℝ} (hh : h ∈ Ioc 0 1)
    {z : Plane} (hz : ‖z‖ ≤ 1) (θ : ℝ) :
    HasDerivAt (fun t => component G κ h m z t k l)
      (component G κ h m z θ k (l+1)) θ := by
  obtain ⟨f,hf,he⟩ := represent hG hR hB (by omega : 1+2*(k+l) ≤ D)
  obtain ⟨g,_,hd⟩ := hf.next hG hR hB hs
  have ht : DifferentiableAt ℝ (fun t => component G κ h m z t k l) θ := by
    rw [funext (he κ m h hh z hz)]
    exact ((hd h hh z hz θ).const_mul _).differentiableAt
  unfold component
  rw [iteratedDeriv_succ]
  exact ht.hasDerivAt

theorem component_bound (hG : ContDiff ℝ D G) (hR : Radius G D B) (hB : 0 ≤ B)
    (hs : 1+2*(k+l) ≤ D) (κ m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ ≤ 1 → ∀ θ,
      ‖component G κ h m z θ k l‖ ≤ C*h^gweight (m-5/2) k l*decay (k+l) D h z θ := by
  obtain ⟨f,hf,he⟩ := represent hG hR hB hs
  obtain ⟨C,hC,hb⟩ := hf.bound hR hB (by omega)
  refine ⟨|κ| * C,by positivity,?_⟩
  intro h hh z hz θ
  have hp := hh.1
  rw [he κ m h hh z hz θ,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp m)]
  refine (mul_le_mul_of_nonneg_left (hb h hh z hz θ) (by positivity)).trans_eq ?_
  rw [show gweight (m-5/2) k l = m-((k+l:ℕ):ℝ) by unfold gweight; push_cast; ring,
    Real.rpow_sub hp,Real.rpow_natCast,inv_pow]
  ring

theorem uniform_component (hG : ConeDecay G c D) (hs : 1+2*r ≤ D) (κ m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ ≤ 1 → ∀ θ,
      ∀ k l, k+l ≤ r →
      ‖component G κ h m z θ k l‖ ≤ C*h^gweight (m-5/2) k l*decay (k+l) D h z θ := by
  obtain ⟨_,hg,B,hB,hr⟩ := hG
  have he : ∀ k l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (k+l ≤ r →
      ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ ≤ 1 → ∀ θ,
      ‖component G κ h m z θ k l‖ ≤ C*h^gweight (m-5/2) k l*decay (k+l) D h z θ) := by
    intro k l
    by_cases hkl : k+l ≤ r
    · obtain ⟨C,hC,hb⟩ := component_bound hg hr hB.le (by omega : 1+2*(k+l) ≤ D) κ m
      exact ⟨C,hC,fun _ => hb⟩
    exact ⟨0,le_rfl,fun h => (hkl h).elim⟩
  choose F hF using he
  refine ⟨cap r F,cap_nonneg _ _,?_⟩
  intro h hh z hz θ k l hkl
  have hp := hh.1
  exact ((hF k l).2 hkl h hh z hz θ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_cap (by omega : k ≤ r) (by omega : l ≤ r) F)
      (by positivity)) (decay_nonneg hp _ _ _ _))

#print axioms represent
#print axioms component_deriv
#print axioms component_bound
#print axioms uniform_component
end Helmholtz.P1S5Cone
end
