import EscapeMetric
import EscapeAnnulus

/-!
Lemma 4.8. Uniform finite phase-space partition with orientation.
The centers and the smooth factors depend on the numerical bounds
and the original cutoffs. The sign is chosen once per patch and
escape function, before the Hamiltonian branch and time are supplied.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set Metric
open scoped ContDiff
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding

def localized (f : Plane → ℂ) {n : ℕ} (a : Fin n → Plane → ℂ) : Prop :=
  (∀ j, ContDiff ℝ ∞ (a j) ∧ HasCompactSupport (a j) ∧ tsupport (a j) ⊆ tsupport f) ∧
  ∀ x, f x = ∑ j, a j x

theorem small_partition {r : ℝ} (hr : 0 < r) {f : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ (n : ℕ) (z : Fin n → Plane) (a : Fin n → Plane → ℂ), localized f a ∧
      ∀ j, z j ∈ tsupport f ∧ ∀ x ∈ tsupport (a j), ‖z j - x‖ ≤ r := by
  classical
  let U := fun x : tsupport f => ball x.val (r/2)
  have hcov : tsupport f ⊆ ⋃ x, U x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos hr)⟩
  have hc : IsCompact (tsupport f) := hk
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) hcov
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  let z := fun j => ((e j).val).val
  let b (j : Fin n) : ContDiffBump (z j) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let p := fun j : Fin n => fun x : Plane => (b j x : ℂ)
  let A := fun j => ball (z j) (r/2)
  have hp (j : Fin n) : ContDiff ℝ ∞ (p j) :=
    Complex.ofRealCLM.contDiff.comp (b j).contDiff
  have hone (j : Fin n) (x : Plane) (hx : x ∈ A j) : p j x = 1 := by
    unfold p
    rw [(b j).one_of_mem_closedBall (ball_subset_closedBall hx),Complex.ofReal_one]
  have cover (x : Plane) (hx : x ∈ tsupport f) :
      ∃ j ∈ (Finset.univ : Finset (Fin n)), x ∈ A j := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hys,hxy⟩ := mem_iUnion.mp hy
    refine ⟨e.symm ⟨y,hys⟩,Finset.mem_univ _,?_⟩
    simpa only [A,z,U,Equiv.apply_symm_apply] using hxy
  obtain ⟨a,ha,hsum⟩ := allocate A p (fun _ => isOpen_ball) hp hone
    Finset.univ f hf cover
  have hsub (j : Fin n) : tsupport (a j) ⊆ tsupport f :=
    fun _ hx => ((ha j (Finset.mem_univ j)).2 hx).1
  refine ⟨n,z,a,⟨?_,hsum⟩,?_⟩
  · intro j
    exact ⟨(ha j (Finset.mem_univ j)).1,hc.of_isClosed_subset
      isClosed_closure (hsub j),hsub j⟩
  · intro j
    refine ⟨(e j).val.property,?_⟩
    intro x hx
    have hsub' : tsupport (p j) ⊆ tsupport (b j) := by
      apply closure_mono
      intro y hy
      change (b j y : ℂ) ≠ 0 at hy
      exact fun h => hy (by rw [h,Complex.ofReal_zero])
    have hb := hsub' ((ha j (Finset.mem_univ j)).2 hx).2
    rw [(b j).tsupport_eq,Metric.mem_closedBall,dist_comm,dist_eq_norm_sub] at hb
    exact hb

def signedMomentum (rev : Bool) (p : Plane) := if rev then -p else p
def signedTime (rev : Bool) (t : ℝ) := if rev then -t else t

theorem sign_at_center (f : Plane → ℝ) (x p : Plane) :
    ∃ rev : Bool, 0 ≤ fderiv ℝ f x (signedMomentum rev p) := by
  rcases le_total 0 (fderiv ℝ f x p) with hp | hp
  · exact ⟨false,hp⟩
  · exact ⟨true,by simpa [signedMomentum] using hp⟩

theorem orbit_orientation {m : Plane → ℝ} {X P : ℝ → Plane}
    (sol : solves m X P) (he : energy m X P 0 = 1) (rev : Bool) :
    let Y := fun t => X (signedTime rev t)
    let Q := fun t => signedMomentum rev (P (signedTime rev t))
    solves m Y Q ∧ energy m Y Q 0 = 1 := by
  cases rev with
  | false => exact ⟨sol,he⟩
  | true =>
    refine ⟨reverse_orbit sol,?_⟩
    simpa [energy,signedTime,signedMomentum] using he


/-- Quantitative control of the derivative pairing along a segment.
Only differentiability of Df and the norm bound are used. -/
theorem derivative_drift {f : Plane → ℝ} {D : ℝ} {K : Set Plane}
    (hk : Convex ℝ K)
    (h₂ : ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ f) x ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ D)
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) (p : Plane) :
    fderiv ℝ f x p - fderiv ℝ f y p ≤ D*‖x-y‖*‖p‖ := by
  let z := fun t : ℝ => y + t • (x-y)
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z t ∈ K := by
    have he : z t = (1-t) • y + t • x := by
      rw [show z t = y + t • (x-y) by rfl,smul_sub,sub_smul,one_smul]
      abel
    rw [he]
    exact hk hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let L : (Plane →L[ℝ] ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun u => u p
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let E := L.mkContinuous ‖p‖ (fun u => by rw [mul_comm]; exact u.le_opNorm _)
  let c := D*‖x-y‖*‖p‖
  let g := fun t => c*t - fderiv ℝ f (z t) p
  let dg := fun t => c - fderiv ℝ (fderiv ℝ f) (z t) (x-y) p
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have dz : HasDerivAt z (x-y) t := by
      simpa only [z,one_smul] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
    have h := (h₂ _ (hz t ht)).1.hasFDerivAt.comp_hasDerivAt t dz
    have hp : HasDerivAt (fun u => fderiv ℝ f (z u) p)
        (fderiv ℝ (fderiv ℝ f) (z t) (x-y) p) t :=
      E.hasFDerivAt.comp_hasDerivAt t h
    simpa only [g,dg,mul_one] using! ((hasDerivAt_id' t).const_mul c).sub hp
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ dg t := by
    let H := fderiv ℝ (fderiv ℝ f) (z t)
    refine sub_nonneg.mpr ((le_abs_self _).trans ?_)
    refine ((H (x-y)).le_opNorm p).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₂ _ (hz _ ht)).2 (norm_nonneg _))
  have h := increase_of_derivative zero_le_one hd hn
  have h₀ : z 0 = y := by simp [z]
  have h₁ : z 1 = x := by simp [z] <;> abel <;> abel
  unfold g at h
  rw [h₀,h₁] at h
  unfold c at h
  linarith only [h]

/-- Optional quantitative version of the gradient modulus. The
partition itself does not assume a uniform second derivative bound. -/
theorem derivative_modulus {f : Plane → ℝ} {D : ℝ} {K : Set Plane}
    (hk : Convex ℝ K) (hd : 0 ≤ D)
    (h₂ : ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ f) x ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ D)
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ D * ‖x-y‖ := by
  refine (fderiv ℝ f x - fderiv ℝ f y).opNorm_le_bound (by positivity) ?_
  intro p
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs]
  have h := derivative_drift hk h₂ hy hx p
  rw [norm_sub_rev y x] at h
  exact abs_le.mpr ⟨by linarith only [h],derivative_drift hk h₂ hx hy p⟩

def phaseRadius (C D δ τ : ℝ) := capRadius C D δ τ / (C+1)

theorem rectangle_angle {m f : Plane → ℝ} {C D δ τ : ℝ}
    (hm : Coefficient m C) (hδ : 0 < δ) (hτ : 0 < τ) (hD : 0 ≤ D)
    {z x p q : Plane}
    (hd : ‖fderiv ℝ f z‖ ≤ D) (he : ‖q‖^2 = m x)
    (hzx : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ phaseRadius C D δ τ)
    (hpq : ‖p-q‖ ≤ phaseRadius C D δ τ)
    (hp : 0 ≤ fderiv ℝ f z p) :
    -((4*δ/C)*τ/4) ≤ fderiv ℝ f x ((2/m x) • q) := by
  have hC := hm.cp
  have hm₀ := hm.pos x
  have hq : ‖q‖ ≤ C := by
    apply le_of_sq_le_sq _ hC.le
    rw [he]
    linarith only [hm.upper x,mul_nonneg hC.le (sub_nonneg.mpr hm.one)]
  let r := phaseRadius C D δ τ
  have hr : 0 < r := div_pos (cap_positive hC hD hδ hτ) (by positivity)
  have h₁ : fderiv ℝ f z p - fderiv ℝ f z q ≤ D*r := by
    rw [← map_sub]
    exact (le_abs_self _).trans (((fderiv ℝ f z).le_opNorm _).trans
      (mul_le_mul hd hpq (norm_nonneg _) hD))
  have h₃ : fderiv ℝ f z q - fderiv ℝ f x q ≤ r*C := by
    rw [← ContinuousLinearMap.sub_apply]
    exact (le_abs_self _).trans (((fderiv ℝ f z - fderiv ℝ f x).le_opNorm q).trans
      (mul_le_mul hzx hq (norm_nonneg _) hr.le))
  have hdiff : -fderiv ℝ f x q ≤ (D+1)*r*(C+1) := by
    linarith only [hp,h₁,h₃,hr,mul_nonneg (mul_nonneg hD hr.le) hC.le]
  have hb : 2/m x ≤ 2*C := by
    rw [show 2/m x = 2*(1/m x) by ring]
    exact mul_le_mul_of_nonneg_left (hm.inv x) (by norm_num)
  have hstep : (2/m x)*(-fderiv ℝ f x q) ≤ (4*δ/C)*τ/4 := by
    refine (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2/m x)).trans ?_
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (D+1)*r*(C+1))).trans_eq ?_
    unfold r phaseRadius capRadius
    field_simp [hC.ne',(by positivity : D+1 ≠ 0),(by positivity : C+1 ≠ 0)] <;> ring
  rw [map_smul,smul_eq_mul]
  rw [mul_neg] at hstep
  linarith only [hstep]


/-- The oriented branch starts from X(0), regardless of the sign.
The branch need only stay in the convexity region for its own times. -/
theorem rectangle_trace {ι : Type*} {v : ι → Plane → ℝ} {i : ι}
    {C D δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hD : 0 ≤ D)
    {z p : Plane} {rev : Bool}
    (hd : ‖fderiv ℝ (v i) z‖ ≤ D)
    (hp : 0 ≤ fderiv ℝ (v i) z (signedMomentum rev p))
    {m : Plane → ℝ} {X P : ℝ → Plane}
    (hm : Coefficient m C) (sol : solves m X P) (he : energy m X P 0 = 1)
    (hzx : ‖fderiv ℝ (v i) z - fderiv ℝ (v i) (X 0)‖ ≤ phaseRadius C D δ τ)
    (hpq : ‖p-P 0‖ ≤ phaseRadius C D δ τ)
    {t : ℝ} (ht : τ ≤ t)
    (hconv : ∀ s ∈ Icc 0 t, Positive m (v i) δ (X (signedTime rev s))) :
    ConformalTrace v τ (4*δ/C) (i,X 0,X (signedTime rev t)) := by
  let Y := fun s => X (signedTime rev s)
  let Q := fun s => signedMomentum rev (P (signedTime rev s))
  have hunit : solves m Y Q ∧ energy m Y Q 0 = 1 := orbit_orientation sol he rev
  have hY : Y 0 = X 0 := by cases rev <;> simp [Y,signedTime]
  have hQ : ‖signedMomentum rev p - Q 0‖ ≤ phaseRadius C D δ τ := by
    cases rev with
    | false => exact hpq
    | true =>
      change ‖-p - -P (-0)‖ ≤ _
      rw [neg_zero,show -p - -P 0 = -(p - P 0) by abel,norm_neg]
      exact hpq
  have ha : -((4*δ/C)*τ/4) ≤ fderiv ℝ (v i) (Y 0) (velocity m Y Q 0) := by
    refine rectangle_angle hm hδ hτ hD hd
      (momentum_square hm.diff hm.pos hunit.1 hunit.2 0) ?_ hQ hp
    rw [hY]
    exact hzx
  have ht' := trace_of_hamilton (v := v) (i := i) hm hunit.1 hunit.2 hδ hτ ht hconv ha
  rw [hY] at ht'
  exact ht'

/-- Uniform geometric phase-space cover. The families a, b, their
cardinalities and their supports are chosen before v, m and h.
Orientation is constant on each full closed support rectangle, even
if the sign of Dv(q) varies on it. No positive margin at the center
is required. -/
theorem oriented_partition.{u} {C D δ τ s : ℝ} (hs : 0 < s)
    (hC : 0 < C) (hD : 0 ≤ D) (hδ : 0 < δ) (hτ : 0 < τ)
    {φ ψ : Plane → ℂ} (hφ : ContDiff ℝ ∞ φ) (hkφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hkψ : HasCompactSupport ψ) :
    ∃ (n l : ℕ) (a : Fin n → Plane → ℂ) (b : Fin l → Plane → ℂ),
      localized φ a ∧ localized ψ b ∧
      (∀ x p, φ x * ψ p = ∑ j, ∑ k, a j x * b k p) ∧
      ∀ {ι : Type u} (v : ι → Plane → ℝ) (i : ι),
      (∀ x ∈ tsupport φ, ‖fderiv ℝ (v i) x‖ ≤ D) →
      (∀ x ∈ tsupport φ, ∀ y ∈ tsupport φ, ‖x-y‖ < s →
        ‖fderiv ℝ (v i) x - fderiv ℝ (v i) y‖ ≤ phaseRadius C D δ τ) →
      ∀ j k, ∃ rev : Bool, ∀ (m : Plane → ℝ) (X P : ℝ → Plane),
        Coefficient m C → solves m X P → energy m X P 0 = 1 →
        X 0 ∈ tsupport (a j) → P 0 ∈ tsupport (b k) →
        ∀ t : ℝ, τ ≤ t →
        (∀ s ∈ Icc 0 t, Positive m (v i) δ (X (signedTime rev s))) →
        ConformalTrace v τ (4*δ/C) (i,X 0,X (signedTime rev t)) := by
  have hr : 0 < phaseRadius C D δ τ :=
    div_pos (cap_positive hC hD hδ hτ) (by positivity)
  obtain ⟨n,z,a,ha,hz⟩ := small_partition (half_pos hs) hφ hkφ
  obtain ⟨l,p,b,hb,hp⟩ := small_partition hr hψ hkψ
  refine ⟨n,l,a,b,ha,hb,?_,?_⟩
  · intro x q
    rw [ha.2,hb.2,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  intro ι v i hd hmod j k
  obtain ⟨rev,hsign⟩ := sign_at_center (v i) (z j) (p k)
  refine ⟨rev,?_⟩
  intro m X P hm sol he hx hq t ht hconv
  exact rectangle_trace (v := v) (i := i) hδ hτ hD (hd _ (hz j).1) hsign hm sol he
    (hmod _ (hz j).1 _ ((ha.1 j).2.2 hx) (((hz j).2 _ hx).trans_lt (half_lt_self hs)))
    ((hp k).2 _ hq) ht hconv

#print axioms small_partition
#print axioms sign_at_center
#print axioms orbit_orientation
#print axioms derivative_drift
#print axioms derivative_modulus
#print axioms rectangle_angle
#print axioms rectangle_trace
#print axioms oriented_partition

end Helmholtz.Nontrapping.EscapeGraph
end
