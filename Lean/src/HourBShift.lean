import HourBResolvent

/-! Lemma 5.2, lines 1529–1538. Subtract the physical source before
changing the coefficient of the outer correction. The point singularity
is subtracted in the sense of distributions. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.SmoothRows Helmholtz.Paper.WKB
open Helmholtz.Direct.Cut (Space)
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1300000

variable {k L : ℝ} {n : Medium} {v w u F S : Wave} {J : Wave → ℂ}

def approximate (k : ℝ) (n : Medium) (w F S : Wave) (J : Wave → ℂ) : Prop :=
  ∀ φ : Wave, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let g := fun x ↦ w x * testAction (1/k) n.n φ x -
      ((1/k:ℝ):ℂ)^2 * ((F x+S x)*φ x)
    Integrable g volume ∧ (∫ x, g x) = J φ

theorem remove_point (hk : 0 < k) (hw : approximate k n w F S J)
    (hu : equation (1/k) n.n u J) : rawForced k n.n (w-u) (F+S) := by
  intro φ hφ ht
  obtain ⟨hi,he⟩ := hw φ hφ ht
  obtain ⟨hj,hf⟩ := hu φ hφ ht
  let a := fun x ↦ w x * testAction (1/k) n.n φ x - ((1/k:ℝ):ℂ)^2*((F x+S x)*φ x)
  let b := fun x ↦ u x * testAction (1/k) n.n φ x
  have hx : (fun x ↦ (w-u) x * (-lap φ x - (k:ℂ)^2*(n.n x:ℂ)*φ x) - (F+S) x * φ x) =
      (fun x ↦ (k:ℂ)^2*(a x-b x)) := by
    have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
    funext x
    simp only [a,b,Pi.sub_apply,Pi.add_apply,testAction]
    push_cast
    field_simp
    <;> ring
  dsimp only
  rw [hx]
  refine ⟨(hi.sub hj).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hi hj,he,hf,sub_self,mul_zero]

theorem radiating_cutoff (hw : ∀ x, 7 < ‖x‖ → w x = 0) (k : ℝ) :
    radiates (1/k) w := by
  have hh : ∀ᶠ x in Bornology.cobounded Plane, w =ᶠ[𝓝 x] fun _ ↦ (0:ℂ) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (7:ℝ))]
      with x hx
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hw y hy
  constructor
  · filter_upwards [hh] with x hx
    exact (show DifferentiableAt ℝ (fun _ : Plane ↦ (0:ℂ)) x from differentiableAt_const _).congr_of_eventuallyEq hx
  apply tendsto_const_nhds.congr'
  filter_upwards [hh] with x hx
  have hz : w x = 0 := hx.eq_of_nhds
  simp [radial,hx.fderiv_eq,hz]

def shiftedLoad (n : Medium) (k : ℝ) (U F : Wave) : Wave :=
  fun x ↦ F x + (k:ℂ)^2*(((n.n x:ℂ)-1)*U x)

theorem shift_free (hv : rawForced k n.n v (F+S)) (hu : rawForced k 1 u S) :
    rawForced k n.n (v-u) (shiftedLoad n k u F) := by
  intro φ hφ ht
  obtain ⟨hi,he⟩ := hv φ hφ ht
  obtain ⟨hj,hf⟩ := hu φ hφ ht
  let a := fun x ↦ v x * (-lap φ x-(k:ℂ)^2*(n.n x:ℂ)*φ x)-(F+S) x*φ x
  let b := fun x ↦ u x * (-lap φ x-(k:ℂ)^2*((1:Plane → ℝ) x:ℂ)*φ x)-S x*φ x
  have hx : (fun x ↦ (v-u) x * (-lap φ x-(k:ℂ)^2*(n.n x:ℂ)*φ x) -
      shiftedLoad n k u F x * φ x) = fun x ↦ a x-b x := by
    funext x
    simp only [a,b,Pi.one_apply,Complex.ofReal_one,Pi.sub_apply,Pi.add_apply,shiftedLoad]
    ring
  dsimp only
  rw [hx]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hf,sub_zero]

theorem shift_support (n : Medium) (k : ℝ) (u : Wave) (hf : ∀ x, 7 < ‖x‖ → F x = 0) :
    tsupport (shiftedLoad n k u F) ⊆ closedBall (0:Plane) 7 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  exact hx (by simp [shiftedLoad,hf x h,n.exterior x (by linarith)])

theorem shifted_values (hL : 1 ≤ L) {g q f : Space} (hu : agreesOn u g L)
    (hq : ∀ᵐ x : Plane, q x = ((n.n x:ℂ)-1)*g x) (hf : ∀ᵐ x : Plane, f x = F x) (k : ℝ) :
    ∀ᵐ x : Plane, (f+(k:ℂ)^2 • q) x = shiftedLoad n k u F x := by
  filter_upwards [hu,hq,hf,Lp.coeFn_add f ((k:ℂ)^2 • q),Lp.coeFn_smul ((k:ℂ)^2) q]
    with x hx hy hz ha hb
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,hz,hy,shiftedLoad]
  by_cases h : ‖x‖ ≤ L
  · rw [hx h]
  simp [n.exterior x (by linarith)]

theorem local_of_raw (hk : 0 < k) (hv : rawForced k n.n v (F+S))
    (hs : ∀ x, ‖x‖ < L → S x = 0) : localEquation L k n.n v F := by
  intro φ hφ
  obtain ⟨hi,he⟩ := hv φ hφ.1 hφ.2.1
  let a := fun x ↦ v x * (-lap φ x-(k:ℂ)^2*(n.n x:ℂ)*φ x)-(F+S) x*φ x
  have hx : (fun x ↦ v x * (-((1/k:ℝ):ℂ)^2*lap φ x) -
      ((n.n x:ℂ)*v x+((1/k:ℝ):ℂ)^2*F x)*φ x) =
      fun x ↦ ((1/k:ℝ):ℂ)^2*a x := by
    funext x
    have hz : S x * φ x = 0 := by
      by_cases h : φ x = 0
      · simp [h]
      have hm := hφ.2.2 (subset_tsupport φ h)
      rw [hs x (by simpa [mem_ball] using hm),zero_mul]
    have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
    rw [show a x = v x * (-lap φ x-(k:ℂ)^2*(n.n x:ℂ)*φ x)-F x*φ x by
      simp only [a,Pi.add_apply,add_mul,hz,add_zero]]
    push_cast
    field_simp
    <;> ring
  dsimp only
  rw [hx]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,show (∫ x, a x) = 0 from he,mul_zero]

#print axioms remove_point
#print axioms shift_free
#print axioms local_of_raw
end Helmholtz.Simple.Upper.Defect
end
