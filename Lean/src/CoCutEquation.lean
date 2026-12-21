import CoPhysicalSource

/- Lemma 4.5, equation fieldsmooth. The cutoff resolvent is the
solution operator for the UNSCALED equation -Δ-k² n. The weak
equation in HelmholtzDifference is scaled by k⁻². The factor k² is
derived, not absorbed into the cutoff resolvent bound. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate ContDiff
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.Virial

def rawForced (k : ℝ) (n : Medium) (u F : Wave) : Prop :=
  ∀ φ : Wave, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let b := fun x => u x * (-lap φ x - ((k:ℂ)^2)*(n x:ℂ)*φ x) - F x * φ x
    Integrable b volume ∧ (∫ x : Plane, b x) = 0

def cutResolvent (R : Resolvent) (n : Medium) (k r L : ℝ) : Prop :=
  ∀ (d F : Wave) (f : Space),
    Continuous d → tsupport F ⊆ closedBall (0:Plane) r →
    (∀ᵐ x : Plane, f x = F x) →
    rawForced k n d F → radiates (1/k) d → agreesOn d (R f) L

theorem remove_scale {u F : Wave} {n : Medium} {k : ℝ} (hk : 0 < k)
    (h : forced (1/k) n u F) :
    rawForced k n u (fun x => (k:ℂ)^2 * F x) := by
  intro φ hφ ht
  obtain ⟨hi,he⟩ := h φ hφ ht
  have hn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hu : (fun x => u x * (-lap φ x - (k:ℂ)^2*(n x:ℂ)*φ x) -
      ((k:ℂ)^2*F x)*φ x) =
      (fun x => (k:ℂ)^2 * (u x * testAction (1/k) n φ x - F x * φ x)) := by
    funext x
    unfold testAction
    push_cast
    field_simp
    <;> ring
  dsimp only
  rw [hu]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he,mul_zero]

theorem resolvent_representation {n : Medium} {k r L : ℝ} {R : Resolvent}
    {d F : Wave} {f : Space}
    (hk : 0 < k) (hr : cutResolvent R n k r L) (hd : Continuous d)
    (hs : tsupport F ⊆ closedBall (0:Plane) r)
    (hf : ∀ᵐ x : Plane, f x = F x)
    (he : forced (1/k) n d F) (ho : radiates (1/k) d) :
    agreesOn d (((k:ℂ)^2) • R f) L := by
  have hcut : tsupport (fun x => (k:ℂ)^2*F x) ⊆ closedBall (0:Plane) r := by
    apply Subset.trans _ hs
    apply closure_mono
    intro x hx
    change F x ≠ 0
    intro h
    exact hx (by simp [h])
  have hp : ∀ᵐ x : Plane, ((k:ℂ)^2 • f : Space) x = (k:ℂ)^2*F x := by
    filter_upwards [Lp.coeFn_smul ((k:ℂ)^2) f,hf] with x hx h
    rw [hx,Pi.smul_apply,h,smul_eq_mul]
  simpa only [map_smul] using hr _ _ _ hd hcut hp (remove_scale hk he) ho

theorem delta_l2 {n : Medium} {k r L b h C D : ℝ} {R : Resolvent}
    {d F : Wave} {f : Space} {g : CircleL2}
    (hk : 0 < k) (hh : 0 < h) (hb : h*k ≤ b) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (hr : cutResolvent R n k r L) (hR : ‖R‖ ≤ C/k)
    (hd : Continuous d) (hs : tsupport F ⊆ closedBall (0:Plane) r)
    (hf : ∀ᵐ x : Plane, f x = F x)
    (he : forced (1/k) n d F) (ho : radiates (1/k) d)
    (hu : ‖f‖ ≤ D*h^(2+mu)*‖g‖) :
    ∃ w : Space, agreesOn d w L ∧ ‖w‖ ≤ (C*b*D)*h^(1+mu)*‖g‖ := by
  refine ⟨_,resolvent_representation hk hr hd hs hf he ho,?_⟩
  simpa only [neg_smul,norm_neg] using scaled_resolvent hk hh hb hc hD hR hu

#print axioms remove_scale
#print axioms resolvent_representation
#print axioms delta_l2
end Helmholtz.Paper.SmoothRows
end
