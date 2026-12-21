import RayMinimum

/- The prescribed disk distance is an infimum over C¹ paths. The
Hamilton ray attains that very infimum. For H=|p|²/m the distance is
twice the elapsed Hamilton time. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

open BTwo
variable {m : Plane → ℝ} {X P : ℝ → Plane} {x y : Plane} {T : ℝ}

theorem speed_cont (hm : Coefficient m 2) (h : solves m X P) (T : ℝ) :
    Continuous (raySpeed m X P T) := by
  have hx : Continuous X := continuous_iff_continuousAt.mpr fun u => (h u).1.continuousAt
  have hp : Continuous P := continuous_iff_continuousAt.mpr fun u => by
    obtain ⟨v,hv,_⟩ := (h u).2
    exact hv.continuousAt
  exact (continuous_const.div (hm.diff.continuous.comp hx)
    (fun t => (hm.pos (X t)).ne')).smul hp

theorem reparam_ray (h : solves m X P) (T t : ℝ) :
    HasDerivAt (fun r => X (T*r)) (raySpeed m X P T (T*t)) t := by
  have hd := (h (T*t)).1.scomp t ((hasDerivAt_id' t).const_mul T)
  have he : (T*1) • ((2/m (X (T*t))) • P (T*t)) = raySpeed m X P T (T*t) := by
    unfold raySpeed
    rw [smul_smul]
    congr 1
    ring
  rw [he] at hd
  exact hd

theorem flight_data (hm : Coefficient m 2) (hl : ∀ z, 1/2 ≤ m z)
    (h : solves m X P) (he : energy m X P 0 = 1) (ht : T ∈ Ioc (0:ℝ) 2)
    (hin : ∀ u ∈ Icc 0 T, ‖X u‖ ≤ 1/3) :
    path (X 0) (X T) (fun t => X (T*t)) ∧
      ∀ t ∈ seg, cost m (fun r => X (T*r)) t = 2*T := by
  let γ : ℝ → Plane := fun t => X (T*t)
  have hγ : ContDiff ℝ 1 γ := by
    rw [contDiff_one_iff_deriv]
    have hd : deriv γ = fun t => raySpeed m X P T (T*t) :=
      funext fun t => (reparam_ray h T t).deriv
    rw [hd]
    exact ⟨fun t => (reparam_ray h T t).differentiableAt,
      (speed_cont hm h T).comp (continuous_const.mul continuous_id)⟩
  have hp : path (X 0) (X T) γ := by
    refine ⟨hγ.contDiffOn,by simp [γ],by simp [γ],?_⟩
    intro t ht'
    change X (T*t) ∈ closedBall (0:Plane) (1/3)
    rw [mem_closedBall,dist_zero_right]
    exact hin _ ⟨mul_nonneg ht.1.le ht'.1, mul_le_of_le_one_right ht.1.le ht'.2⟩
  have hv (t : ℝ) (h' : t ∈ seg) : cost m γ t = 2*T := by
    have heq : velocity γ t = raySpeed m X P T (T*t) :=
      (reparam_ray h T t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t h')
    have hs : (cost m γ t)^2 = (2*T)^2 := by
      rw [cost,heq,mul_pow,Real.sq_sqrt (hm.pos _).le]
      change m (X (T*t))*‖raySpeed m X P T (T*t)‖^2 = _
      rw [(at_speed hm hl h he ht (T*t)).1]
      ring
    nlinarith [cost_nonnegative m γ t,ht.1]
  exact ⟨hp,hv⟩

theorem flight_cost (hm : Coefficient m 2) (hl : ∀ z, 1/2 ≤ m z)
    (h : solves m X P) (he : energy m X P 0 = 1) (ht : T ∈ Ioc (0:ℝ) 2)
    (hin : ∀ u ∈ Icc 0 T, ‖X u‖ ≤ 1/3) :
    2*T ∈ values m (X 0) (X T) := by
  let γ : ℝ → Plane := fun t => X (T*t)
  obtain ⟨hp,hv⟩ := flight_data hm hl h he ht hin
  have heq : (∫ t in (0:ℝ)..1, cost m γ t) = 2*T := by
    calc
      _ = ∫ _ in (0:ℝ)..1, 2*T := by
        apply intervalIntegral.integral_congr
        intro t h'
        rw [uIcc_of_le zero_le_one] at h'
        exact hv t h'
      _ = _ := by simp
  have hmem := hp.member m
  rwa [heq] at hmem

theorem ray_attains (hm : Coefficient m 2) (hl : ∀ z, 1/2 ≤ m z)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hD : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (h : solves m X P) (he : energy m X P 0 = 1) (ht : T ∈ Ioc (0:ℝ) 2)
    (hin : ∀ u ∈ Icc 0 T, ‖X u‖ ≤ 1/3) :
    IsLeast (values m (X 0) (X T)) (2*T) :=
  ⟨flight_cost hm hl h he ht hin,fun _ ha => lower_cost hm hl hf hD h he ht ha⟩

theorem connecting_minimum (hm : Coefficient m 2) (hl : ∀ z, 1/2 ≤ m z)
    (hf : ∀ z w, |m z-m w| ≤ ‖z-w‖/2000)
    (hD : ∀ z w, ‖fderiv ℝ m z - fderiv ℝ m w‖ ≤ ‖z-w‖/2000)
    (hc : connects m (1/3)) (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    ∃ X P : ℝ → Plane, ∃ t ∈ Ioc (0:ℝ) 2, X 0 = x ∧ X t = y ∧
      solves m X P ∧ energy m X P 0 = 1 ∧ (∀ u ∈ Icc 0 t, ‖X u‖ ≤ 1/3) ∧
      IsLeast (values m x y) (2*t) ∧ sInf (values m x y) = 2*t ∧
      ∀ Y Q : ℝ → Plane, ∀ s : ℝ, 0 < s → Y 0 = x → Y s = y →
        solves m Y Q → energy m Y Q 0 = 1 → t = s ∧ X = Y ∧ P = Q := by
  have hx' : ‖x‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hx
  have hy' : ‖y‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hy
  obtain ⟨X,P,t,ht,h₀,h₁,h,he,hin,hu⟩ := hc x y hx' hy' hxy
  have hv := ray_attains hm hl hf hD h he ht hin
  rw [h₀,h₁] at hv
  exact ⟨X,P,t,ht,h₀,h₁,h,he,hin,hv,hv.csInf_eq,hu⟩

#print axioms speed_cont
#print axioms reparam_ray
#print axioms flight_data
#print axioms flight_cost
#print axioms ray_attains
#print axioms connecting_minimum
end Helmholtz.Concentration.Virial
end
