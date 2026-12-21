import NextB2WholeDisk

/-! Localized geodesic transform, opposite inequality to the
compactness estimate. Uniformity is explicit and the domain of
integration in both slots is the full plane. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Kernel (mixed M cover liftR)
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.P1S5Gain (Inside)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open MeasureTheory Filter Set Metric
set_option maxHeartbeats 2200000

variable {s : Survey} {a : Medium} {S : Set Medium} {g : Coeffs} {C D B R c : ℝ}

def Input (s : Survey) (a : Medium) (v q : Contrast) :=
  ∀ᵐ x ∂volume, q x = cut s x*omega a x*v x

theorem input_exists (hp : Symbols s a D) (v : Contrast) :
    ∃ q, Input s a v q ∧ Inside (radiusMid s) q := by
  let f := fun x => cut s x*omega a x*v x
  have hc : Continuous (omega a) :=
    a.cont.sqrt.sqrt.inv₀ (fun x => (fourth_positive a x).ne')
  have hm : Measurable f := (((cut_smooth s).continuous.mul hc).measurable.mul
    (Lp.stronglyMeasurable v).measurable)
  obtain ⟨L,hL⟩ := hp.sigma.2.1.exists_bound_of_continuous hp.sigma.1.continuous
  have hi : MemLp f 2 volume := by
    refine ((Lp.memLp v).const_mul L).of_le hm.aestronglyMeasurable ?_
    filter_upwards with x
    unfold f
    change ‖cut s x * omega a x * v x‖ ≤ ‖L * v x‖
    rw [norm_mul,norm_mul L,Real.norm_eq_abs]
    have hu : ‖cut s x*omega a x‖ ≤ L := by
      simpa only [sigma,Complex.norm_real] using hL x
    exact mul_le_mul_of_nonneg_right (hu.trans (le_abs_self L)) (norm_nonneg (v x))
  refine ⟨hi.toLp f,hi.coeFn_toLp,?_⟩
  filter_upwards [hi.coeFn_toLp] with x hx
  intro h
  rw [hx]
  simp [f,cut_zero h]

theorem input_symbol {v q : Contrast} (hi : Input s a v q) :
    ∀ᵐ x ∂volume, liftR q x = liftR v x*sigma s a x := by
  filter_upwards [hi] with x hx
  rw [liftR,liftR,hx,sigma,Complex.ofReal_mul,mul_comm]

theorem form_split (hR : s.D ≤ R) (hc : 0 < c) (hg : g.OnDisk R c B)
    (he : FullIdentityE s a g) {v q : Contrast} (hi : Input s a v q) :
    normalPair s a v =ᵐ[volume.prod volume] fun w =>
      2*P1S5Gain.direct q q w + mixed (matrix s g) v v w := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi,
    Measure.quasiMeasurePreserving_snd.ae hi,P1S5Riesz.off_diag] with w hx hy hn
  rw [normalPair,P1S5Gain.direct,mixed,matrix_eq hR hc hg he _ _ (sub_ne_zero.mp hn),hx,hy]
  unfold residual localized RayForms.residual RayForms.normal RayForms.principal omega
  ring

theorem forward_identity (hs : s.Valid S) (ha : a ∈ S) (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a)
    (hR : s.D ≤ R) (hc : 0 < c) (hg : g.OnDisk R c B)
    (he : FullIdentityE s a g) (hk : SmoothKernel s g C) {v q : Contrast}
    (hi : Input s a v q) (hq : Inside (radiusMid s) q) :
    ‖J s a v‖^2 = 2*(∫ w, P1S5Gain.direct q q w ∂(volume.prod volume)) +
      inner ℝ v (hk.regular.bound.act v) := by
  have h₁ := (P1S5Gain.direct_int hq hq).const_mul (2:ℝ)
  have h₂ := hk.regular.bound.mixed_int v v
  have h₃ := form_split hR hc hg he hi
  have hm : Integrable (normalPair s a v) (volume.prod volume) :=
    (h₁.add h₂).congr h₃.symm
  rw [pair_normal hs ha h,← integral_prod _ hm,integral_congr_ae h₃,
    integral_add h₁ h₂,integral_const_mul,hk.regular.bound.pair]

def rayCost (s : Survey) (C D : ℝ) :=
  Real.sqrt (2*directCost D + 4*M (cover C (2*radiusMid s)))

theorem ray_bound (hs : s.Valid S) (ha : a ∈ S) (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a)
    (hR : s.D ≤ R) (hc : 0 < c) (hg : g.OnDisk R c B) (he : FullIdentityE s a g)
    (hk : SmoothKernel s g C) (hp : Symbols s a D) (hd : 0 ≤ D)
    {v : Contrast} (hv : Integrable (⇑v) volume) :
    ‖J s a v‖ ≤ rayCost s C D * ‖half v‖ := by
  obtain ⟨q,hi,hq⟩ := input_exists hp v
  have hmain := weighted_direct hp.sigma hd hv hq (input_symbol hi)
  have hm := hk.regular.bound.mass
  have he' := (le_abs_self _).trans (hk.regular.hminus_one hv v)
  have hd' := P1S5Gain.down_le_half v
  have hE : inner ℝ v (hk.regular.bound.act v) ≤
      4*M (cover C (2*radiusMid s))*‖half v‖*‖half v‖ := he'.trans (by gcongr)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [forward_identity hs ha h hR hc hg he hk hi hq,mul_pow,
    Real.sq_sqrt (add_nonneg (mul_nonneg (by norm_num) (direct_cost_pos D))
      (mul_nonneg (by norm_num) hm.le))]
  exact (add_le_add (mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ) ≤ 2)) hE).trans_eq
    (by ring)

theorem back_test (hs : s.Valid S) (ha : a ∈ S) (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a)
    (hR : s.D ≤ R) (hc : 0 < c) (hg : g.OnDisk R c B) (he : FullIdentityE s a g)
    (hk : SmoothKernel s g C) (hp : Symbols s a D) (hd : 0 ≤ D)
    (f : InData s.b) {v : Contrast} (hv : Integrable (⇑v) volume) :
    |∫ x, v x * back s a f x| ≤ (rayCost s C D*‖f‖)*‖half v‖ := by
  rw [← back_pair h]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (ray_bound hs ha h hR hc hg he hk hp hd hv)
      (norm_nonneg _)).trans_eq (by ring))

end Helmholtz.Simple.Upper.HalfOrder
end
