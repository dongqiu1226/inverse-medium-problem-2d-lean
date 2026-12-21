import CnVelocityLimit

/-!
Lemma 2.1, lines 179–180 and 395–401. Work with the actual initial point and velocity. Nontrapping is stated for complete unit-speed geodesics leaving every compact set in both directions.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


open Mollify

def MetricFlow (m : Fn) :=
  (∀ x v : Plane, ∃! z : ℝ → State, z 0 = (x,v) ∧ geodesic m z) ∧
  ∀ z : ℝ → State, geodesic m z →
    ∀ M : ℕ → Fn, convergesC1 M m → (∀ i, ContDiff ℝ 1 (M i)) →
      (∀ i x, 0 < M i x) →
      ∀ Z : ℕ → ℝ → State, (∀ i, geodesic (M i) (Z i)) →
        Tendsto (fun i ↦ Z i 0) atTop (𝓝 (z 0)) → UniformTime Z z

def Nontrapping (m : Fn) :=
  ∀ z : ℝ → State, geodesic m z → (∀ t, m (z t).1*‖(z t).2‖^2 = 1) →
    ∀ K : Set Plane, IsCompact K →
      (∀ᶠ t in atTop, (z t).1 ∉ K) ∧ (∀ᶠ t in atBot, (z t).1 ∉ K)

variable {m : Fn} {z : ℝ → State} {C : ℝ}

theorem metric_flow (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (h : CompleteFlow m) :
    MetricFlow m := by
  have h₀ := hd.differentiable one_ne_zero
  refine ⟨?_,fun _ hz _ hM hD hP _ hZ hI ↦
    geodesic_stability h hd.continuous hm.pos h₀ hz hM hD hP hZ hI⟩
  intro x v
  obtain ⟨q,hq,hs⟩ := h.1 x ((m x/2) • v)
  change q 0 = lift m (x,v) at hq
  refine ⟨project m ∘ q,⟨?_,hs.to_geodesic hm hd⟩,?_⟩
  · rw [Function.comp_apply,hq,project_lift hm.pos]
  · intro y hy
    have he : lift m ∘ y = q := actual.eq_of_initial h.2.1
      (hy.2.to_actual hm.pos h₀) hs (by rw [Function.comp_apply,hy.1,hq])
    rw [← he]
    funext t
    exact (project_lift hm.pos _).symm

theorem quadratic_acceleration (m : Fn) (x v : Plane) (a : ℝ) :
    acceleration m x (a • v) = a • (a • acceleration m x v) := by
  ext i
  simp only [acceleration,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_left,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

def dilatePath (a : ℝ) (z : ℝ → State) (t : ℝ) : State := ((z (a*t)).1,a • (z (a*t)).2)

theorem geodesic.dilate (h : geodesic m z) (a : ℝ) : geodesic m (dilatePath a z) := by
  intro t
  obtain ⟨hx,hv⟩ := h (a*t)
  have h₀ : HasDerivAt (fun s : ℝ ↦ a*s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  refine ⟨hx.scomp t h₀,?_⟩
  change HasDerivAt (fun s ↦ a • (z (a*s)).2)
    (acceleration m (z (a*t)).1 (a • (z (a*t)).2)) t
  rw [quadratic_acceleration]
  exact (hv.scomp t h₀).const_smul a

theorem Nontrapping.leaves_disk (hn : Nontrapping m)
    (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (R : ℝ) : leaves m R := by
  intro X P hs he _
  let q := fun t ↦ (X t,P t)
  have hq : actual m q := hs
  let z := dilatePath (1/2) (project m ∘ q)
  have hz : geodesic m z := (hq.to_geodesic hm hd).dilate _
  have hu (t : ℝ) : m (z t).1*‖(z t).2‖^2 = 1 := by
    have h₀ : level m (q (1/2*t)) = 1 :=
      (energy_conserved (hd.differentiable one_ne_zero) hm.pos hs 0 _).trans he
    have h₁ := project_speed hm.pos (q (1/2*t))
    rw [h₀] at h₁
    change m (q (1/2*t)).1 * ‖(1/2:ℝ) • (project m (q (1/2*t))).2‖^2 = 1
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    linarith
  have ho := (hn z hz hu _ (isCompact_closedBall (0:Plane) R)).1
  obtain ⟨t,ht,he'⟩ := ((eventually_ge_atTop (0:ℝ)).and ho).exists
  refine ⟨1/2*t,by positivity,?_⟩
  change X (1/2*t) ∉ Metric.closedBall (0:Plane) R at he'
  exact lt_of_not_ge fun hle ↦ he'
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hle))

#print axioms metric_flow
#print axioms quadratic_acceleration
#print axioms geodesic.dilate
#print axioms Nontrapping.leaves_disk

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
