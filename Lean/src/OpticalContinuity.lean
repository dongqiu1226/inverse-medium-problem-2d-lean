import SmallOptics

/- Endpoint continuity of the actual infimum. The time reversal is a
Hamilton path with the sign of momentum reversed. The diagonal is
included, so no measurability assumption on a distance function remains. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

variable {m : Plane → ℝ} {x y z : Plane} {X P : ℝ → Plane}

def optical (m : Plane → ℝ) (x y : Plane) := sInf (values m x y)

theorem solves.reverseTime (h : solves m X P) (s : ℝ) :
    solves m (fun t => X (s-t)) (fun t => -P (s-t)) := by
  intro t
  obtain ⟨hx,v,hv,hf⟩ := h (s-t)
  have ht : HasDerivAt (fun r : ℝ => s-r) (-1) t := (hasDerivAt_id' t).const_sub s
  refine ⟨?_,v,?_,?_⟩
  · simpa [Function.comp_def] using hx.scomp t ht
  · simpa [Function.comp_def] using! (hv.scomp t ht).neg
  intro w
  simpa using hf w

theorem optical_symm {C : ℝ} (hm : Coefficient m C) (ho : opticalMinimum m)
    (hx : x ∈ K) (hy : y ∈ K) : optical m x y = optical m y x := by
  by_cases he : x = y
  · rw [he]
  obtain ⟨X,P,t,ht,h₀,h₁,h,hE,_,_,hd,_⟩ := ho x hx y hy he
  obtain ⟨Y,Q,s,_,_,_,_,_,_,_,hd',hu⟩ := ho y hy x hx (Ne.symm he)
  have hv : energy m (fun u => X (t-u)) (fun u => -P (t-u)) 0 = 1 := by
    simpa only [energy,sub_zero,norm_neg] using
      (energy_conserved hm.diff hm.pos h 0 t).trans hE
  have hs := (hu _ _ t ht.1 (by simpa using h₁) (by simpa using h₀)
    (h.reverseTime t) hv).1
  unfold optical
  rw [hd,hd',hs]

theorem optical_zero (m : Plane → ℝ) (hx : x ∈ K) : optical m x x = 0 := by
  have hp : path x x (fun _ => x) := ⟨contDiffOn_const,rfl,rfl,fun _ _ => hx⟩
  have hz : (0:ℝ) ∈ values m x x := by
    have hv := hp.member m
    have he : cost m (fun _ => x) = fun _ => 0 := by
      funext t
      simp [cost,velocity]
    rw [he,intervalIntegral.integral_zero] at hv
    exact hv
  have hl : IsLeast (values m x x) 0 := by
    refine ⟨hz,?_⟩
    rintro L ⟨γ,_,_,_,_,rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => cost_nonnegative m γ t)
  exact hl.csInf_eq

theorem any_endpoint {C : ℝ} (hm : Coefficient m C) (ho : opticalMinimum m)
    (hx : x ∈ K) (hy : y ∈ K) :
    ∃ X P : ℝ → Plane, ∃ t ∈ Icc (0:ℝ) 2,
      solves m X P ∧ energy m X P 0 = 1 ∧ X 0 = x ∧ X t = y ∧ optical m x y = 2*t := by
  by_cases he : x = y
  · subst y
    obtain ⟨X,P,hx',h,he⟩ := unit_launch hm x
    exact ⟨X,P,0,⟨le_rfl,by norm_num⟩,h,he 0,hx',hx',by rw [optical_zero m hx,mul_zero]⟩
  obtain ⟨X,P,t,ht,h₀,h₁,h,hE,_,_,hd,_⟩ := ho x hx y hy he
  exact ⟨X,P,t,⟨ht.1.le,ht.2⟩,h,hE,h₀,h₁,hd⟩

theorem second_lipschitz (hm : Coefficient m 2) (ho : opticalMinimum m)
    (h₀ : ∀ z, |m z-1| ≤ 1/2000) (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hd : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    |optical m x y-optical m x z| ≤ 4*‖y-z‖ := by
  obtain ⟨X,P,t,ht,h,he,hx',hy',h₁'⟩ := any_endpoint hm ho hx hy
  obtain ⟨Y,Q,s,hs,k,hk,hx'',hz',h₂'⟩ := any_endpoint hm ho hx hz
  rw [h₁',h₂']
  rcases le_total t s with hu|hu
  · have hq := (flight_estimate hm.diff h₀ h₁ hf hd h k he hk
      (hx'.trans hx''.symm) ht.1 hu hs.2).2.1
    rw [hy',hz'] at hq
    rw [abs_of_nonpos (by linarith : 2*t-2*s ≤ 0)]
    linarith
  · have hq := (flight_estimate hm.diff h₀ h₁ hf hd k h hk he
      (hx''.trans hx'.symm) hs.1 hu ht.2).2.1
    rw [hz',hy',norm_sub_rev] at hq
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*t-2*s)]
    linarith

theorem optical_continuous (hm : Coefficient m 2) (ho : opticalMinimum m)
    (h₀ : ∀ z, |m z-1| ≤ 1/2000) (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hd : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000) :
    ContinuousOn (fun xy : Plane × Plane => optical m xy.1 xy.2) (K ×ˢ K) := by
  have hl : LipschitzOnWith 8 (fun xy : Plane × Plane => optical m xy.1 xy.2)
      (K ×ˢ K) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have hp := second_lipschitz hm ho h₀ h₁ hf hd ha.1 ha.2 hb.2
    have hq := second_lipschitz hm ho h₀ h₁ hf hd hb.2 ha.1 hb.1
    rw [optical_symm hm ho hb.2 ha.1,optical_symm hm ho hb.2 hb.1] at hq
    have hx : ‖a.1-b.1‖ ≤ ‖a-b‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hy : ‖a.2-b.2‖ ≤ ‖a-b‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    rw [Real.dist_eq,dist_eq_norm]
    norm_num
    linarith [abs_sub_le (optical m a.1 a.2) (optical m a.1 b.2) (optical m b.1 b.2)]
  exact hl.continuousOn

#print axioms solves.reverseTime
#print axioms optical_symm
#print axioms optical_zero
#print axioms any_endpoint
#print axioms second_lipschitz
#print axioms optical_continuous
end Helmholtz.Concentration.Virial
end
