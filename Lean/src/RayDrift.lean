import MinimizingLimit

/- Section 5.9. A uniform estimate for the position and velocity of a
minimizer relative to its chord. Time T is kept in every bound so no
lower bound on the distance between the endpoints is needed. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

variable {X P : ℝ → Plane} {T ε : ℝ} {m : Plane → ℝ}

theorem force_small (hm : Coefficient m 2) (hl : ∀ x, 1/2 ≤ m x)
    (hD : ∀ x, ‖fderiv ℝ m x‖ ≤ ε)
    (h : solves m X P) (he : energy m X P 0 = 1) (t : ℝ) :
    ∃ v : Plane, HasDerivAt P v t ∧ ‖v‖ ≤ 2*ε := by
  obtain ⟨v,hv,hf⟩ := (h t).2
  refine ⟨v,hv,?_⟩
  have he' := hf v
  rw [real_inner_self_eq_norm_sq,momentum_square hm.diff hm.pos h he] at he'
  have hp := hm.pos (X t)
  have hr : m (X t) * ‖v‖^2 = fderiv ℝ m (X t) v := by
    rw [he']
    field_simp
  have hb := (fderiv ℝ m (X t)).le_opNorm v
  rw [Real.norm_eq_abs,← hr] at hb
  have hv' := (norm_nonneg _).trans (hD (X t))
  have hu := (le_abs_self _).trans (hb.trans
    (mul_le_mul_of_nonneg_right (hD (X t)) (norm_nonneg _)))
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · linarith
  apply le_of_mul_le_mul_right _ hz
  linarith [mul_le_mul_of_nonneg_right (hl (X t)) (sq_nonneg ‖v‖)]

theorem free_drift (hm : Coefficient m 2) (hl : ∀ x, 1/2 ≤ m x)
    (h₀ : ∀ x, |m x-1| ≤ ε) (hD : ∀ x, ‖fderiv ℝ m x‖ ≤ ε)
    (h : solves m X P) (he : energy m X P 0 = 1) (ht : T ∈ Ioc (0:ℝ) 2)
    (u : ℝ) (hu : u ∈ Icc 0 T) :
    ‖raySpeed m X P T u - (2*T) • P 0‖ ≤ 11*T*ε := by
  let V := raySpeed m X P T u
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h₀ 0)
  have hT := ht.1
  have hv : m (X u)*‖V‖^2 = 4*T^2 := (at_speed hm hl h he ht u).1
  have hv' : ‖V‖ ≤ 3*T := by
    nlinarith [mul_le_mul_of_nonneg_right (hl (X u)) (sq_nonneg ‖V‖),norm_nonneg V]
  have hp : ‖P u-P 0‖ ≤ 4*ε := by
    have hP := increment_bound (by positivity : 0 ≤ 2*ε)
      (fun t _ => force_small hm hl hD h he t) hu
    linarith [mul_le_mul_of_nonneg_right (hu.2.trans ht.2) hε]
  have hi : m (X u) • V = (2*T) • P u := by
    unfold V raySpeed
    have hn := (hm.pos (X u)).ne'
    rw [smul_smul]
    congr 1
    field_simp
  have heq : V-(2*T) • P 0 = (1-m (X u)) • V + (2*T) • (P u-P 0) := by
    rw [sub_smul,one_smul,hi,smul_sub]
    abel
  change ‖V-(2*T) • P 0‖ ≤ _
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm,
    abs_of_pos (by positivity : 0 < 2*T)]
  linarith [mul_le_mul (h₀ (X u)) hv' (norm_nonneg V) hε,
    mul_le_mul_of_nonneg_left hp hT.le]

theorem affine_drift {A V : ℝ → Plane} {v : Plane} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ t ∈ seg, HasDerivAt A (V t) t ∧ ‖V t-v‖ ≤ R) :
    ∀ t ∈ seg, ‖A t - chord (A 0) (A 1) t‖ ≤ 2*R ∧
      ‖V t-(A 1-A 0)‖ ≤ 2*R := by
  let F := fun s : ℝ => A s - s • v
  have hd (s : ℝ) (hs : s ∈ seg) : ∃ u, HasDerivAt F u s ∧ ‖u‖ ≤ R := by
    have hlin : HasDerivAt (fun t : ℝ => t • v) v s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const v
    exact ⟨_,(h s hs).1.sub hlin,(h s hs).2⟩
  have he (t : ℝ) (ht : t ∈ seg) : ‖A t - t • v - A 0‖ ≤ R := by
    simpa only [F,zero_smul,sub_zero] using
      (increment_bound hr hd ht).trans (mul_le_of_le_one_left hr ht.2)
  have h₁ : ‖A 1 - A 0 - v‖ ≤ R := by
    simpa only [one_smul,sub_right_comm (A 1) v] using he 1 ⟨zero_le_one,le_rfl⟩
  intro t ht
  constructor
  · have hi : A t - chord (A 0) (A 1) t =
        (A t - t • v - A 0) - t • (A 1-A 0-v) := by
      unfold chord
      rw [smul_sub t (A 1-A 0) v]
      abel
    rw [hi]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    linarith [he t ht,mul_le_of_le_one_left (norm_nonneg (A 1-A 0-v)) ht.2]
  have hi := norm_sub_le (V t-v) (A 1-A 0-v)
  rw [sub_sub_sub_cancel_right] at hi
  linarith [(h t ht).2]

theorem chord_drift {x y : Plane} (hm : Coefficient m 2) (hl : ∀ x, 1/2 ≤ m x)
    (h₀ : ∀ x, |m x-1| ≤ ε) (hD : ∀ x, ‖fderiv ℝ m x‖ ≤ ε)
    (hj : joins m x y X P T) (t : ℝ) (ht : t ∈ seg) :
    ‖X (T*t) - chord x y t‖ ≤ 22*T*ε ∧
      ‖raySpeed m X P T (T*t)-(y-x)‖ ≤ 22*T*ε := by
  obtain ⟨hT,hx,hy,h,he,_⟩ := hj
  have hε := (abs_nonneg _).trans (h₀ 0)
  have hp := hT.1
  have hv := affine_drift (A := fun s => X (T*s)) (V := fun s => raySpeed m X P T (T*s))
    (v := (2*T) • P 0) (by positivity : 0 ≤ 11*T*ε)
    (fun s hs => ⟨reparam_ray h T s,free_drift hm hl h₀ hD h he hT (T*s)
      ⟨mul_nonneg hp.le hs.1,mul_le_of_le_one_right hp.le hs.2⟩⟩) t ht
  simpa only [mul_zero,mul_one,hx,hy,show 2*(11*T*ε)=22*T*ε by ring] using hv

#print axioms force_small
#print axioms free_drift
#print axioms affine_drift
#print axioms chord_drift
end Helmholtz.Concentration.Virial
end
