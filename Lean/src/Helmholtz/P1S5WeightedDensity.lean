import Helmholtz.P1S5Move
import Helmholtz.P1S5HalfUpper

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Weighted tests ωφ are dense in the real L² functions supported in the
enlarged disk. The weight need only be continuous and nonvanishing,
so its product with a test is never assumed to be smooth.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Symbol Set MeasureTheory Metric
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1100000

def omega (n : Medium) (x : Plane) := (fourth n x)⁻¹

theorem omega_cont (n : Medium) : Continuous (omega n) :=
  n.cont.sqrt.sqrt.inv₀ (fun x => (fourth_pos n x).ne')

theorem omega_pos (n : Medium) (x : Plane) : 0 < omega n x :=
  inv_pos.mpr (fourth_pos n x)

def weightedSpace (n : Medium) (r : ℝ) : Submodule ℝ Contrast where
  carrier := {w | ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ ball (0:Plane) r ∧ (w : Plane → ℝ) =ᵐ[volume] fun x => omega n x * f x}
  zero_mem' := ⟨0,contDiff_const,HasCompactSupport.zero,by simp,by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx
    simp [hx]⟩
  add_mem' := by
    rintro v w ⟨f,hf,hf',hs,he⟩ ⟨g,hg,hg',ht,hk⟩
    refine ⟨f+g,hf.add hg,hf'.add hg',(tsupport_add f g).trans (union_subset hs ht),?_⟩
    filter_upwards [he,hk,Lp.coeFn_add v w] with x hx hy hz
    rw [hz,Pi.add_apply,Pi.add_apply,hx,hy,mul_add]
  smul_mem' := by
    rintro c v ⟨f,hf,hf',hs,he⟩
    refine ⟨(fun x => c * f x),contDiff_const.mul hf,hf'.mul_left,?_,?_⟩
    · exact (tsupport_mul_subset_right (f := fun _ => c) (g := f)).trans hs
    filter_upwards [he,Lp.coeFn_smul c v] with x hx hy
    rw [hy,Pi.smul_apply,smul_eq_mul,hx,mul_left_comm]

variable {n : Medium} {r : ℝ} {v : Contrast}

theorem weighted_test (hv : v ∈ weightedSpace n r) :
    ∃ i : Test r, Scaled n i.val v := by
  obtain ⟨f,hd,hc,hs,he⟩ := hv
  have hm : MemLp f 2 volume := hd.continuous.memLp_of_hasCompactSupport hc
  refine ⟨⟨hm.toLp _,f,hd,hc,hs,hm.coeFn_toLp⟩,?_⟩
  filter_upwards [he,hm.coeFn_toLp] with x hx hy
  change v x = (fourth n x)⁻¹ * hm.toLp _ x
  rw [hx,hy]
  rfl

theorem weighted_inside (hv : v ∈ weightedSpace n r) : Inside r v := by
  obtain ⟨f,_,_,hs,he⟩ := hv
  filter_upwards [he] with x hx
  intro h
  have hz : f x = 0 := by
    by_contra hu
    exact (not_lt.mpr h) (mem_ball_zero_iff.mp (hs (subset_tsupport f hu)))
  rw [hx,hz,mul_zero]

theorem weighted_density (n : Medium) (hv : Inside r v) :
    v ∈ closure (weightedSpace n r : Set Contrast) := by
  change v ∈ (weightedSpace n r).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro w hw
  have hl : LocallyIntegrable (fun x => omega n x * w x) volume :=
    locallyIntegrable_iff.mpr (fun K hk => IntegrableOn.continuousOn_mul
      (omega_cont n).continuousOn
      (((Lp.memLp w).locallyIntegrable (by norm_num)).integrableOn_isCompact hk) hk)
  have hz : ∀ᵐ x ∂volume, x ∈ ball (0:Plane) r → omega n x * w x = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hl.locallyIntegrableOn _)
    intro f hd hc hs
    have hm : MemLp (fun x => omega n x * f x) 2 volume :=
      ((omega_cont n).mul hd.continuous).memLp_of_hasCompactSupport hc.mul_left
    have hmem : hm.toLp _ ∈ weightedSpace n r := ⟨f,hd,hc,hs,hm.coeFn_toLp⟩
    have hp := (Submodule.mem_orthogonal _ _).mp hw _ hmem
    rw [L2.inner_def] at hp
    refine (integral_congr_ae ?_).trans hp
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx,Real.inner_apply,smul_eq_mul]
    ring
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hv,hz] with x hx hy
  rw [Pi.zero_apply]
  rcases lt_or_ge ‖x‖ r with h|h
  · have he := (mul_eq_zero.mp (hy (mem_ball_zero_iff.mpr h))).resolve_left (omega_pos n x).ne'
    rw [he,inner_zero_left]
  rw [hx h,inner_zero_right]

#print axioms omega_cont
#print axioms omega_pos
#print axioms weighted_test
#print axioms weighted_inside
#print axioms weighted_density
end Helmholtz.P1S5Gain
end
