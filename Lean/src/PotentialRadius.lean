import CompactC1Net
import CircleReduction

/-!
Lemma 2.1, passage to a neighborhood of a fixed positive potential.
The variation formula for the full Hessian does not differentiate
the coefficient twice. It requires only a gradient bound on the
already constructed function, on the same target set.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

variable {S : Set Plane} {A : Set Fn} {m n f : Fn} {C d G ε : ℝ}

theorem gradient_continuous (h : ∀ x ∈ S, Positive m f d x) :
    ContinuousOn (fderiv ℝ f) S :=
  fun x hx => (h x hx).1.second.continuousAt.continuousWithinAt

theorem gradient_max (hs : IsCompact S) (hne : S.Nonempty)
    (hc : ContinuousOn (fderiv ℝ f) S) :
    ∃ G : ℝ, 0 < G ∧ ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ G := by
  obtain ⟨z,_,hz⟩ := hs.exists_isMaxOn hne hc.norm
  exact ⟨‖fderiv ℝ f z‖+1,by positivity,fun x hx =>
    (show ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f z‖ from hz hx).trans
      (le_add_of_nonneg_right zero_le_one)⟩

theorem hessian_difference (m n f : Fn) (x y : Plane) :
    metricHessian m f x y - metricHessian n f x y =
      (‖y‖^2/2)*fderiv ℝ f x (force m x-force n x) -
      inner ℝ y (force m x-force n x) * fderiv ℝ f x y := by
  rw [metricHessian,metricHessian,map_sub,inner_sub_right,force_inner,force_inner]
  simp only [div_eq_mul_inv]
  ring

theorem hessian_gap (hm : Coefficient m C) (hn : Coefficient n C)
    (hε : 0 ≤ ε) (hc : C1Close n m ε) {x : Plane}
    (hg : ‖fderiv ℝ f x‖ ≤ G) (y : Plane) :
    metricHessian m f x y - metricHessian n f x y ≤
      3/2*G*(forceCost C*ε)*‖y‖^2 := by
  have hC := hm.cp
  have hG := (norm_nonneg _).trans hg
  have hv := force_distance hm hn hε (close_swap hc le_rfl) x
  have hd (v : Plane) : |fderiv ℝ f x v| ≤ G*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have h₁ : (‖y‖^2/2)*fderiv ℝ f x (force m x-force n x) ≤
      (‖y‖^2/2)*(G*(forceCost C*ε)) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((hd _).trans (mul_le_mul_of_nonneg_left hv hG))) (by positivity)
  have h₂ : -(inner ℝ y (force m x-force n x)*fderiv ℝ f x y) ≤
      (‖y‖*(forceCost C*ε))*(G*‖y‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (hd y) (abs_nonneg _)
      (mul_nonneg (norm_nonneg y) ((norm_nonneg _).trans hv))
  rw [hessian_difference,sub_eq_add_neg]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem radius_at (hm : Coefficient m C) (hd : 0 < d) (hG : 0 < G)
    (hg : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ G) (hf : ∀ x ∈ S, Positive m f d x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : Fn, Coefficient n C → C1Close n m ε →
      ∀ x ∈ S, Positive n f ε x := by
  have hC := hm.cp
  have hc : 0 < forceCost C := by unfold forceCost; positivity
  let ε := d/(1+3/2*G*forceCost C)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε+3/2*G*(forceCost C*ε) = d := by
    have hq : 0 < 1+3/2*G*forceCost C := by positivity
    unfold ε
    field_simp
    <;> ring
  refine ⟨ε,hε,?_⟩
  intro n hn hn' x hx
  refine ⟨(hf x hx).1,?_⟩
  intro y
  have h₀ := (hf x hx).2 y
  have h₁ := hessian_gap hm hn hε.le hn' (hg x hx) y
  rw [← he,add_mul] at h₀
  linarith

def works (S : Set Plane) (f m : Fn) (d : ℝ) := ∀ x ∈ S, Positive m f d x

theorem finite_potentials (ha : compactC1 A) (hm : ∀ m ∈ A, Coefficient m C)
    (hs : IsCompact S) (hne : S.Nonempty)
    (single : ∀ m ∈ A, ∃ (f : Fn) (d : ℝ), 0 < d ∧ ∀ x ∈ S, Positive m f d x) :
    ∃ (d : ℝ) (J : Finset Fn), 0 < d ∧ (∀ m ∈ A, ∃ f ∈ J, ∀ x ∈ S, Positive m f d x) ∧
      ∀ f ∈ J, ContinuousOn (fderiv ℝ f) S := by
  have weaken : ∀ f m d r, works S f m d → 0 < r → r ≤ d → works S f m r :=
    fun _ _ _ _ h _ hr x hx => (h x hx).lower hr
  have point (m : Fn) (h : m ∈ A) : ∃ (f : Fn) (d : ℝ), 0 < d ∧
      ∀ n ∈ A, C1Close n m d → works S f n d := by
    obtain ⟨f,d,hd,hf⟩ := single m h
    obtain ⟨G,hG,hg⟩ := gradient_max hs hne (gradient_continuous hf)
    obtain ⟨r,hr,hu⟩ := radius_at (hm m h) hd hG hg hf
    exact ⟨f,r,hr,fun n hn => hu n (hm n hn)⟩
  obtain ⟨d,J,hd,hJ,hJ'⟩ := finite_witnesses (P := works S) ha weaken point
  refine ⟨d,J,hd,hJ,?_⟩
  intro f hf
  obtain ⟨m,_,hp⟩ := hJ' f hf
  exact gradient_continuous hp

#print axioms gradient_continuous
#print axioms gradient_max
#print axioms hessian_difference
#print axioms hessian_gap
#print axioms radius_at
#print axioms finite_potentials

end Helmholtz.Concentration.Shortening.Rounding
end
