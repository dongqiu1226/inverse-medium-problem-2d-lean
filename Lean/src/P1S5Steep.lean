import P1S5Outside

/-!
Class C. Lemma 5.9, source/main.tex 3197–3206.
At a steep chord endpoint outside the vertical strip the incoming
phase need not be small beyond its ordinary order. The change is
small because the true generator carries the extra local factor.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.P1ChordArea
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
set_option maxHeartbeats 1350000

variable {G : Plane → ℂ} {J n q D : ℕ} {h c κ m B C : ℝ} {z : Plane}
    {U V : ListField}

theorem steep (hG : ConeDecay G c D) (hd : 2*(3*J)+J+4 ≤ D)
    (hu : Built G κ m B J left U) (hv : Built G κ m C J right V)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (ho : OutsideLaw G κ m c J U V)
    (hn : n < J) (hq : q ≤ J+1) :
    ∃ K : ℝ, 0 ≤ K ∧ B ≤ K ∧ C ≤ K ∧
      ∀ h ∈ Ioo 0 1, ∀ z : Plane, ‖z‖ = 1/3 → c < |z 0| →
        ∀ θ : ℝ, 1/8 ≤ |sin θ| →
          ‖iteratedDeriv q (phase U h (n+1) z) θ-iteratedDeriv q (phase V h (n+1) z) θ‖ ≤
            K*h^(((n+1:ℕ):ℝ)*(m-5/2)+2-(q:ℝ))*h^((J:ℝ)+2) := by
  have hd' : 2*required J n+J+4 ≤ D := by have := needed hn; omega
  obtain ⟨A,ha,hg⟩ := generator_bound hG hd' κ m
  let L := moveCost (required J n) A (2*C)
  have hl : 0 ≤ L := cap_nonneg _ _
  refine ⟨B+C+L,by linarith,by linarith,by linarith,?_⟩
  intro h hh z hz hc θ hθ
  have hp := hh.1
  have hh' : h ∈ Ioc 0 1 := ⟨hp,hh.2.le⟩
  have hz' : ‖z‖ ≤ 1 := by linarith
  rw [outside_derivative hG hd hu hv ho hh' hz hc hn hq θ]
  have ht : h^((J:ℝ)+2) ∈ Icc 0 1 :=
    ⟨by positivity,Real.rpow_le_one hp.le hh'.2 (by positivity)⟩
  have hy := prior_budget (hv h hh' z hz').2 hn hp hC (gain_mem J hh' z) θ
  have he := (transport_bound z (required J n) ha (by positivity : 0 ≤ 2*C)).2
    hh' ht ((hg h hh' z hz' θ).2 (.inl hθ)) hy n q (by unfold required retained; omega)
  have hs : weight (m-5/2) n q = ((n+1:ℕ):ℝ)*(m-5/2)+2-(q:ℝ) := by
    unfold weight
    push_cast
    rfl
  rw [← hs]
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (show L ≤ B+C+L by linarith)
    (Real.rpow_le_rpow_of_exponent_ge hp hh'.2 (by linarith))
    (by positivity) (by positivity)) ht.1)

theorem built_oblique (hG : ConeDecay G c D) (hd : 2*(3*J)+J+4 ≤ D)
    (hc : c < 1/32) (hu : Built G κ m B J left U) (hv : Built G κ m C J right V)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (ho : OutsideLaw G κ m c J U V) (E : Set Plane) :
    Oblique J E 1 (m-5/2) (phase U) (phase V) := by
  apply oblique hc
  intro i hi hi' k hk
  cases i with
  | zero => omega
  | succ n =>
    obtain ⟨K,hK,hb,hc,he⟩ := steep hG hd hu hv hB hC ho (by omega : n < J) hk
    exact ⟨K,hK,hu.projected hB hb hi',hv.projected hC hc hi',he⟩

#print axioms steep
#print axioms built_oblique
end Helmholtz.P1S5Flow
end
