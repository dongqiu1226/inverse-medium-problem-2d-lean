import HourBLocal

/-! Apply the exact Green equation and the optical transport equations
to the two cutoffs. No volume remainder or residual equation is assumed
for the approximate field. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Radial (Profile)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Helmholtz.Direct.Comparison (freeField)
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1800000

variable {s : Survey} {o : Observation} {k N t : ℝ} {n : Medium}
  {d : Transport} {p : Beam} {a : Settings s} {η χ : ScalarField} {H : Profile}

def pole (s : Survey) (t : ℝ) := boundaryPoint s.b t

theorem pole_norm (s : Survey) (t : ℝ) : ‖pole s t‖ = s.b :=
  boundary_radius (zero_lt_one.trans (s.hd.trans s.hb)) _

def trial (s : Survey) (d : Transport) (p : Beam) (χ η : ScalarField)
    (H : Profile) (k t : ℝ) := cutWave χ (stitched d p η H (pole s t) k)

def OuterRepresentation (a : Settings s) (d : Transport) (p : Beam) (χ η : ScalarField)
    (H : Profile) (k t : ℝ) :=
  ∀ x, ‖x‖ ≤ a.L → a.d.phase k (freeField H k
    (outerTerm χ (stitched d p η H (pole s t) k)) x)

theorem Gluing.defect (c : ClassicalFacts H) (hh : HankelAway H)
    (hk : 1 ≤ k) (ha : s.b < a.L) (hr : 1+2*d.r ≤ s.b)
    (hN : 0 ≤ N) (hB : d.total N ≤ a.B) (hcol : Collar d H N k)
    (hχ : ReceiverCut χ a.L) (h : Gluing d p n χ η k (pole s t))
    (hF : Continuous (pointField s o n k t - freesource H (pole s t) k))
    (ht : OuterRepresentation a d p χ η H k t) :
    At a H o n k t (trial s d p χ η H k t) := by
  let y := pole s t
  let v := stitched d p η H y k
  let u := freesource H y k
  have hk' := zero_lt_one.trans_le hk
  have hy : ‖y‖ < a.L := (pole_norm s t).trans_lt ha
  have hχ' := hχ.localOne hy
  have hv : ∀ x, x ≠ y → LocalC v x := h.regular hk' hh
  have hu : ∀ x, x ≠ y → LocalC u x := fun x hx ↦ (hh k hk' x y hx).1
  have he : v =ᶠ[𝓝 y] u := h.near (by simpa [y] using d.hr) H
  have hq : cutWave χ v =ᶠ[𝓝 y] u := by
    filter_upwards [hχ',he] with x h₁ h₂
    simp [cutWave,h₁,h₂]
  have hcut (x : Plane) (hx : x ≠ y) : LocalC (cutWave χ v) x :=
    LocalC.cut (Eventually.of_forall (fun _ ↦ hχ.smooth.contDiffAt)) (hv x hx)
  have houter := hχ.outer_compact v
  refine ⟨?_,?_,coreTerm n k χ v y,outerTerm χ v,?_,core_measurable hχ.smooth hv n k,
    ?_,?_,(hχ.outer_continuous hy hv).memLp_of_hasCompactSupport houter,houter,?_,ht⟩
  · have hc := (smooth_difference hq hcut hu).continuous.sub hF
    change Continuous ((cutWave χ v-u)-(pointField s o n k t-u)) at hc
    rwa [sub_sub_sub_cancel_right] at hc
  · intro x hx
    simp [trial,cutWave,hχ.outside x hx]
  · exact patch_test hk' hχ.smooth hχ' he hv hu (freePointE c s hk' t)
      (fun x hx ↦ (hh k hk' x y hx).2) n
  · intro x hx
    simp [coreTerm,hχ.outside x hx]
  · refine hχ.core_bound n k (div_nonneg a.hB (Real.sqrt_nonneg _)) ?_
    intro x hx hc
    rw [div_eq_mul_inv]
    exact (h.bound hk hh hN hcol (hr.trans_eq (pole_norm s t).symm) hx hc).trans
      (mul_le_mul_of_nonneg_right hB (ε_pos hk').le)
  exact fun x hx ↦ outer_vanish (hχ.localOne hx) v

theorem Gluing.interior (hk : 0 < k) (ha : s.b < a.L) (hr : 1+2*d.r ≤ s.b)
    (hχ : ReceiverCut χ a.L) (h : Gluing d p n χ η k (pole s t))
    (x : Plane) (hx : x ∈ ball (0:Plane) 1) :
    trial s d p χ η H k t x = p.field d k x ∧
      |p.smoothed d k x - p.b x| ≤ d.M*ε k := by
  have h₀ : ‖x‖ < 1 := by simpa [mem_ball] using hx
  have h₁ := norm_add_le (pole s t-x) x
  rw [sub_add_cancel,norm_sub_rev,pole_norm] at h₁
  have hz : 2*d.r < ‖x-pole s t‖ := by linarith
  have hc := hχ.inside x (h₀.trans_le a.hL)
  have hp := h.equations x (by simp [hc]) (by linarith [d.hr])
  refine ⟨?_,hp.replacement hk⟩
  rw [trial,cutWave,hc,Complex.ofReal_one,one_mul]
  exact (h.far hz H).eq_of_nhds

#print axioms Gluing.defect
#print axioms Gluing.interior
end Helmholtz.Simple.Upper.Defect
end
