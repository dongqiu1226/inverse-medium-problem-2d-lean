import CenterDisk

/-!
Appendix A. A two-sided seam argument. Neither the exterior function
nor its derivatives are used inside the inner circle. In particular,
no differentiability at the extinction point is assumed.
-/
noncomputable section
open Filter Set
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

def patch (p : Plane) (r R ε : ℝ) (f g : Fn) (x : Plane) :=
  if ‖x-p‖ < r then g x else if R < ‖x-p‖ then offset f (ε*shift) x else blend ε f g x

variable {m f g : Fn} {p x : Plane} {r R ε δ : ℝ}

theorem norm_sub_cont (p : Plane) : Continuous (fun x => ‖x-p‖) := by fun_prop

theorem patch_inner (he : 0 < ε) (hr : r < R)
    (hx : ‖x-p‖ ≤ r) (hs : ‖x-p‖ = r →
      ContinuousAt f x ∧ ContinuousAt g x ∧ f x - g x < -ε) :
    patch p r R ε f g =ᶠ[𝓝 x] g := by
  rcases hx.lt_or_eq with hl | hl
  · filter_upwards [(norm_sub_cont p).continuousAt.eventually (Iio_mem_nhds hl)] with y hy
    change ‖y-p‖ < r at hy
    rw [patch,if_pos hy]
  · obtain ⟨hf,hg,hu⟩ := hs hl
    have ht : ‖x-p‖ < R := by linarith
    filter_upwards [(norm_sub_cont p).continuousAt.eventually (Iio_mem_nhds ht),
      (hf.sub hg).eventually (Iio_mem_nhds hu)] with y hy hz
    change ‖y-p‖ < R at hy
    change f y-g y < -ε at hz
    unfold patch
    split
    · rfl
    · rw [if_neg (not_lt.mpr hy.le),blend,cap_in he hz.le,add_zero]

theorem patch_outer (he : 0 < ε) (hr : r < R)
    (hx : R ≤ ‖x-p‖) (hs : ‖x-p‖ = R →
      ContinuousAt f x ∧ ContinuousAt g x ∧ ε < f x - g x) :
    patch p r R ε f g =ᶠ[𝓝 x] offset f (ε*shift) := by
  have ht : r < ‖x-p‖ := hr.trans_le hx
  have hu : ∀ᶠ y in 𝓝 x, r < ‖y-p‖ :=
    (norm_sub_cont p).continuousAt.eventually (Ioi_mem_nhds ht)
  rcases hx.lt_or_eq with h | h
  · filter_upwards [hu,(norm_sub_cont p).continuousAt.eventually (Ioi_mem_nhds h)] with y hy hz
    change r < ‖y-p‖ at hy
    change R < ‖y-p‖ at hz
    rw [patch,if_neg (not_lt.mpr hy.le),if_pos hz]
  · obtain ⟨hf,hg,hs'⟩ := hs h.symm
    filter_upwards [hu,(hf.sub hg).eventually (Ioi_mem_nhds hs')] with y hy hz
    change r < ‖y-p‖ at hy
    change ε < f y-g y at hz
    rw [patch,if_neg (not_lt.mpr hy.le)]
    split
    · rfl
    · rw [blend,cap_out he hz.le,offset]
      ring

theorem patch_mid (hl : r < ‖x-p‖) (hu : ‖x-p‖ < R) :
    patch p r R ε f g =ᶠ[𝓝 x] blend ε f g := by
  filter_upwards [(norm_sub_cont p).continuousAt.eventually (Ioi_mem_nhds hl),
    (norm_sub_cont p).continuousAt.eventually (Iio_mem_nhds hu)] with y hy hz
  change r < ‖y-p‖ at hy
  change ‖y-p‖ < R at hz
  rw [patch,if_neg (not_lt.mpr hy.le),if_neg (not_lt.mpr hz.le)]

theorem patch_positive (he : 0 < ε) (hr : r < R)
    (hf : r ≤ ‖x-p‖ → Positive m f δ x)
    (hg : ‖x-p‖ ≤ R → Positive m g δ x)
    (hi : ‖x-p‖ = r → f x-g x < -ε)
    (ho : ‖x-p‖ = R → ε < f x-g x) :
    Positive m (patch p r R ε f g) δ x := by
  rcases le_or_gt ‖x-p‖ r with hl | hl
  · have h := hg (hl.trans hr.le)
    apply h.transfer (patch_inner he hr hl ?_)
    intro hx
    exact ⟨(hf hx.ge).1.first.continuousAt,h.1.first.continuousAt,hi hx⟩
  rcases le_or_gt R ‖x-p‖ with hu | hu
  · have h := hf hl.le
    apply (h.offset _).transfer (patch_outer he hr hu ?_)
    intro hx
    exact ⟨h.1.first.continuousAt,(hg hx.le).1.first.continuousAt,ho hx⟩
  exact (Positive.blend he (hf hl.le) (hg hu.le)).transfer (patch_mid hl hu)

def amplitude (R l H : ℝ) := (H-l)/(3*R^2)
def floorValue (l H : ℝ) := l + (H-l)/3
def margin (l H : ℝ) := (H-l)/4
def insertCenter (f : Fn) (p : Plane) (r R l H : ℝ) :=
  patch p r R (margin l H) f (bowl p (amplitude R l H) (floorValue l H))

/-- A positive Hessian on the part r ≤ |x-p|, two separated boundary
values and the local metric bound give a positive Hessian on the whole
target set. The set is arbitrary and need not be open. -/
theorem center_extension {C l H : ℝ} (hm : Coefficient m C)
    (hp : 0 < r) (hr : r < R) (hu : R ≤ centerRadius C)
    (hd : 0 < δ) (hl : l < H) (S : Set Plane)
    (hf : ∀ x ∈ S, r ≤ ‖x-p‖ → Positive m f δ x)
    (hi : ∀ x ∈ S, ‖x-p‖ = r → f x ≤ l)
    (ho : ∀ x ∈ S, ‖x-p‖ = R → H ≤ f x) :
    ∃ δ' : ℝ, 0 < δ' ∧
      (∀ x ∈ S, Positive m (insertCenter f p r R l H) δ' x) ∧
      ∀ x : Plane, R < ‖x-p‖ →
        insertCenter f p r R l H x = f x + margin l H*shift := by
  have hR := hp.trans hr
  have ha : 0 < amplitude R l H := div_pos (sub_pos.mpr hl) (by positivity)
  have hε : 0 < margin l H := div_pos (sub_pos.mpr hl) (by norm_num)
  refine ⟨min δ (amplitude R l H),lt_min hd ha,?_,?_⟩
  · intro x hx
    refine patch_positive hε hr (fun h => (hf x hx h).lower (min_le_left _ _))
      (fun h => (bowl_positive hm ha p _ (h.trans hu)).lower (min_le_right _ _)) ?_ ?_
    · intro hi'
      rw [bowl,floorValue,margin]
      linarith [hi x hx hi',mul_nonneg ha.le (sq_nonneg ‖x-p‖)]
    · intro ho'
      have hv : amplitude R l H*R^2 = (H-l)/3 := by unfold amplitude; field_simp
      rw [bowl,ho',hv,floorValue,margin]
      linarith [ho x hx ho']
  · intro x hx
    rw [insertCenter,patch,if_neg (not_lt.mpr (hr.trans hx).le),if_pos hx,offset]

#print axioms norm_sub_cont
#print axioms patch_inner
#print axioms patch_outer
#print axioms patch_mid
#print axioms patch_positive
#print axioms center_extension

end Helmholtz.Concentration.Shortening.Rounding
end
