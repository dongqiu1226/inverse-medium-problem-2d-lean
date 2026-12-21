import CnJet

/-!
Lemma 2.1, lines 396–401. Radius and lower constant are chosen before the perturbed coefficient. The jet condition is local, so the conclusion also applies to C¹ extensions of functions on the closed ball.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

def NearBall (m n : Fn) (R δ : ℝ) :=
  ∀ x : Plane, ‖x‖ ≤ R → Jet n m δ x

def ConvexBall (m f : Fn) (R d : ℝ) :=
  ∀ x : Plane, ‖x‖ ≤ R → ∀ y : Plane, d * (m x * ‖y‖^2) ≤ metricHessian m f x y

variable {m n f : Fn} {R C d G ε : ℝ}

theorem uniform_jet_radius (hm : Bounds m C) (hd : 0 < d) (hG : 0 < G) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ n : Fn, ∀ x : Plane,
      Jet n m ε x → ∀ f : Fn, Positive m f d x → ‖fderiv ℝ f x‖ ≤ G →
      0 < n x ∧ Positive n f (d/2) x ∧
      ∀ y : Plane, c * (n x * ‖y‖^2) ≤ metricHessian n f x y := by
  have hC := hm.cp
  have hF : 0 < forceCost C := by unfold forceCost; positivity
  let D := 3*G*forceCost C
  have hD : 0 < D := by unfold D; positivity
  let ε := min (1/(2*C)) ((d/2)/D)
  have hε : 0 < ε := by unfold ε; positivity
  let c := (d/2)/(2*C)
  have hc : 0 < c := by unfold c; positivity
  have hi : D*ε ≤ d/2 := (le_div_iff₀' hD).mp (min_le_right _ _)
  refine ⟨ε,c,hε,hc,?_⟩
  intro n x hx f hf hg
  obtain ⟨hp,hb,hn⟩ := hm.neighbour (min_le_left _ _) hx
  have hv : ‖force m x-force n x‖ ≤ (2*forceCost C)*ε := by
    rw [norm_sub_rev]
    exact jet_force hm hp hb hε.le hx
  have he (y : Plane) : (d/2)*‖y‖^2 ≤ metricHessian n f x y := by
    have ht := hessian_shift hv hg y
    have hw := mul_le_mul_of_nonneg_right hi (sq_nonneg ‖y‖)
    unfold D at hw
    linarith only [hw,ht,hf.2 y]
  refine ⟨hp,⟨hf.1,he⟩,?_⟩
  intro y
  rw [← mul_assoc]
  apply le_trans _ (he y)
  have ha : c*(2*C) = d/2 := div_mul_cancel₀ _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hn hc.le).trans_eq ha) (sq_nonneg _)

theorem robust_ball (hm : Bounds m C) (hR : 0 ≤ R) (hd : 0 < d)
    (hf : ∀ x : Plane, ‖x‖ ≤ R → Positive m f d x) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ n : Fn, NearBall m n R ε →
      (∀ x : Plane, ‖x‖ ≤ R → 0 < n x) ∧ ConvexBall n f R c := by
  let S := Metric.closedBall (0:Plane) R
  have hs : IsCompact S := isCompact_closedBall _ _
  have hn : S.Nonempty := ⟨0,Metric.mem_closedBall_self hR⟩
  have hp : ∀ x ∈ S, Positive m f d x := by
    intro x hx
    exact hf x (by simpa [S,Metric.mem_closedBall] using hx)
  obtain ⟨G,hG,hg⟩ := gradient_max hs hn (gradient_continuous hp)
  obtain ⟨ε,c,hε,hc,hu⟩ := uniform_jet_radius hm hd hG
  refine ⟨ε,c,hε,hc,?_⟩
  intro n he
  have h (x : Plane) (hx : ‖x‖ ≤ R) :=
    hu n x (he x hx) f (hf x hx) (hg x (by simpa [S,Metric.mem_closedBall] using hx))
  exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2.2⟩

#print axioms uniform_jet_radius
#print axioms robust_ball

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
