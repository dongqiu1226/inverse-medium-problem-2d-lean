import ShootingBall

/- The endpoint map now hits every nearby target. The support condition
keeps the full connecting trajectory inside the disk. The construction
proves existence and uniqueness of a ray, independently of any
minimizing or variational identification. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {m : Plane → ℝ} {x y : Plane}

theorem short_hits
    (hm : Differentiable ℝ m) (h₀ : ∀ z, |m z-1| ≤ 1/2000)
    (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hd : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    {v w : LaunchBall} {X P Y Q : ℝ → Plane} {t s : ℝ}
    (hv : Launch m x v X P t) (hw : Launch m x w Y Q s) :
    ‖X t - Y s - (2:ℝ) • ((v:Plane)-(w:Plane))‖ ≤ ‖(v:Plane)-(w:Plane)‖ := by
  obtain ⟨h,he,hx,ht,hu⟩ := hv
  obtain ⟨k,hk,hy,hs,hz⟩ := hw
  rw [← hu,← hz]
  rcases le_total t s with hts|hts
  · exact (flight_estimate hm h₀ h₁ hf hd h k he hk (hx.trans hy.symm)
      ht.1 hts hs.2).2.2.2
  · have h' := (flight_estimate hm h₀ h₁ hf hd k h hk he (hy.trans hx.symm)
      hs.1 hts ht.2).2.2.2
    rw [← norm_neg (X t-Y s-(2:ℝ) • (t • P 0-s • Q 0)),show -(X t-Y s-(2:ℝ) • (t • P 0-s • Q 0)) =
      Y s-X t-(2:ℝ) • (s • Q 0-t • P 0) by rw [smul_sub,smul_sub]; abel,
      norm_sub_rev (t • P 0)]
    exact h'

theorem hit_ball {C : ℝ} (hm : Coefficient m C)
    (h₀ : ∀ z, |m z-1| ≤ 1/2000) (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hd : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (hxy : x ≠ y) (hdist : ‖y-x‖ ≤ 1) :
    ∃ X P : ℝ → Plane, ∃ t ∈ Ioc (0:ℝ) 2,
      X 0 = x ∧ X t = y ∧ solves m X P ∧ energy m X P 0 = 1 := by
  have hl : 1/2 ≤ m x := by linarith [(abs_le.mp (h₀ x)).1]
  choose X P T h using launch_all hm x hl
  let G := fun v => X v (T v)
  have ho : G origin = x := by
    obtain ⟨hs,he,hx,_,hp⟩ := h origin
    have hq := momentum_square hm.diff hm.pos hs he 0
    have hp' : P origin 0 ≠ 0 := by
      intro ha
      rw [ha,norm_zero,hx] at hq
      nlinarith
    have ht : T origin = 0 :=
      (smul_eq_zero.mp (show T origin • P origin 0 = 0 from hp)).resolve_right hp'
    unfold G
    rw [ht,hx]
  obtain ⟨v,hv⟩ := solve_displacement ho hdist
    (fun u v => short_hits hm.diff h₀ h₁ hf hd (h u) (h v))
  obtain ⟨hs,he,hx,ht,_⟩ := h v
  have hpos : 0 < T v := ht.1.lt_of_ne (by
    intro e
    apply hxy
    change X v (T v) = y at hv
    rw [← e,hx] at hv
    exact hv)
  exact ⟨X v,P v,T v,⟨hpos,ht.2⟩,hx,hv,hs,he⟩

def connects (m : Plane → ℝ) (R : ℝ) : Prop :=
  ∀ x y : Plane, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y →
    ∃ X P : ℝ → Plane, ∃ t ∈ Ioc (0:ℝ) 2,
      X 0 = x ∧ X t = y ∧ solves m X P ∧ energy m X P 0 = 1 ∧
      (∀ u ∈ Icc 0 t, ‖X u‖ ≤ R) ∧
      ∀ Y Q : ℝ → Plane, ∀ s : ℝ, 0 < s → Y 0 = x → Y s = y →
        solves m Y Q → energy m Y Q 0 = 1 → t = s ∧ X = Y ∧ P = Q

theorem connects_ball {C R : ℝ} (hR : R ≤ 1/2) (hm : Coefficient m C)
    (hflat : flatOutside m R) (hu : hitUnique m)
    (h₀ : ∀ z, |m z-1| ≤ 1/2000) (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hd : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000) : connects m R := by
  intro x y hx hy hxy
  have hdist : ‖y-x‖ ≤ 1 := by linarith [norm_sub_le y x]
  obtain ⟨X,P,t,ht,hx',hy',h,he⟩ := hit_ball hm h₀ h₁ hf hd hxy hdist
  have h₁' : ‖X 0‖ ≤ R := by rw [hx']; exact hx
  have h₂' : ‖X t‖ ≤ R := by rw [hy']; exact hy
  refine ⟨X,P,t,ht,hx',hy',h,he,ball_segment hm hflat h he h₁' h₂',?_⟩
  intro Y Q s hs hx'' hy'' k hk
  exact hu X P Y Q h k he hk (hx'.trans hx''.symm) t s ht.1 hs
    (hy'.trans hy''.symm) (h₁'.trans hR) (h₂'.trans hR)

#print axioms short_hits
#print axioms hit_ball
#print axioms connects_ball
end Helmholtz.Concentration.Virial
end
