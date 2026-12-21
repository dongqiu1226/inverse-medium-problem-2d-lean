import ScGridPadding

/-!
Paper 4.8, lines 1205–1211 and 1231. Build the finite
positive family by smooth product bumps around half-momenta.
The common aperture is fixed before choosing the support radius.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Metric


def halfMoment (z : Phase) : Phase := (z.1,(2:ℝ)⁻¹ • z.2)
def outputSet (ℓ : Fn) := halfMoment '' (closedBall (0:Plane) (3/2) ×ˢ tsupport ℓ)

structure OutputPair (z : Phase) (d : ℝ) (b : Phase → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  range : ∀ w, b w ∈ Icc (0:ℝ) 1
  support : tsupport b ⊆ closedBall z d
  spatial : ∀ w ∈ tsupport b, ‖w.1‖ < 2
  angle : commonAngle (1/8) 4 1 b b
  center : b z = 1

variable {ℓ : Fn} {d : ℝ} {z : Phase}

theorem compact_output (hk : HasCompactSupport ℓ) : IsCompact (outputSet ℓ) := by
  have hp : IsCompact (tsupport ℓ) := hk
  exact ((isCompact_closedBall (0:Plane) (3/2)).prod hp).image
    (show Continuous halfMoment from continuous_fst.prodMk
      ((continuous_const (y := (2:ℝ)⁻¹)).smul continuous_snd))

theorem output_domain (hb : ∀ p ∈ tsupport ℓ, ‖p‖ ∈ Ioo (1/2:ℝ) 4)
    (hz : z ∈ outputSet ℓ) : ‖z.1‖ ≤ 3/2 ∧ ‖z.2‖ ∈ Icc (1/4:ℝ) 2 := by
  obtain ⟨⟨x,p⟩,⟨hx,hp⟩,rfl⟩ := hz
  change x ∈ closedBall (0:Plane) (3/2) at hx
  rw [mem_closedBall,dist_zero_right] at hx
  obtain ⟨hu,hv⟩ := hb p hp
  refine ⟨hx,?_⟩
  change ‖(2:ℝ)⁻¹ • p‖ ∈ Icc (1/4:ℝ) 2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact ⟨by linarith,by linarith⟩

theorem output_angle (hp : ‖z.2‖ ∈ Icc (1/4:ℝ) 2)
    {b : Phase → ℝ} (hs : tsupport b ⊆ closedBall z d)
    (hd : d ≤ 1/16) : commonAngle (1/8) 4 1 b b := by
  have close (y : Phase) (hy : y ∈ tsupport b) :
      dist z.2 y.2 ≤ aperture (1/4) 2 := by
    have h := hs hy
    rw [mem_closedBall,dist_comm,Prod.dist_eq] at h
    exact (le_max_right _ _).trans (h.trans (by unfold aperture; linarith))
  have hang : (2:ℝ) ≤ ‖unitDir z.2 + unitDir z.2‖ := by
    rw [← two_smul ℝ, norm_smul,unit_dir (norm_pos_iff.mp (by linarith [hp.1])),
      Real.norm_eq_abs]
    norm_num
  intro x p q hu hv
  have he := angular_enlargement (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    hp hp hang (close _ hu) (close _ hv)
  norm_num at he ⊢
  exact he


theorem output_bump (hx : ‖z.1‖ ≤ 3/2) (hp : ‖z.2‖ ∈ Icc (1/4:ℝ) 2)
    (he : 0 < d) (hu : d ≤ 1/16) :
    ∃ b : Phase → ℝ, OutputPair z d b ∧ ∀ w ∈ ball z (d/2), b w = 1 := by
  let a : ContDiffBump z.1 := ⟨d/2,d,half_pos he,half_lt_self he⟩
  let c : ContDiffBump z.2 := ⟨d/2,d,half_pos he,half_lt_self he⟩
  let b := separatedSymbol a c
  have hs : tsupport b ⊆ closedBall z d := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := box_support a c hw
    change w.1 ∈ tsupport a at h₁
    change w.2 ∈ tsupport c at h₂
    rw [a.tsupport_eq,mem_closedBall] at h₁
    rw [c.tsupport_eq,mem_closedBall] at h₂
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le h₁ h₂
  have hone (w : Phase) (hw : w ∈ ball z (d/2)) : b w = 1 := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hw
    have h₁ := a.one_of_mem_closedBall (mem_closedBall.mpr hw.1.le)
    have h₂ := c.one_of_mem_closedBall (mem_closedBall.mpr hw.2.le)
    simp [b,separatedSymbol,h₁,h₂]
  refine ⟨b,⟨(a.contDiff.comp contDiff_fst).mul (c.contDiff.comp contDiff_snd),
    (isCompact_closedBall z d).of_isClosed_subset isClosed_closure hs,?_,hs,?_,
    output_angle hp hs hu,hone _ (mem_ball_self (half_pos he))⟩,hone⟩
  · intro w
    exact ⟨mul_nonneg a.nonneg c.nonneg,
      (mul_le_of_le_one_right a.nonneg c.le_one).trans a.le_one⟩
  intro w hw
  have h := hs hw
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_eq_norm_sub] at h
  linarith [h.1,norm_sub_norm_le w.1 z.1]

theorem finite_outputs (hk : HasCompactSupport ℓ)
    (hb : ∀ p ∈ tsupport ℓ, ‖p‖ ∈ Ioo (1/2:ℝ) 4) (he : 0 < d) :
    ∃ (n : ℕ) (z : Fin n → Phase) (b : Fin n → Phase → ℝ),
      (∀ i, z i ∈ outputSet ℓ ∧ OutputPair (z i) d (b i)) ∧
      ∀ w ∈ outputSet ℓ, 1 ≤ ∑ i, b i w * b i w := by
  classical
  let δ := min d (1/16)
  have hd : 0 < δ := by unfold δ; positivity
  let U := fun w : outputSet ℓ ↦ ball w.val (δ/2)
  have hc : outputSet ℓ ⊆ ⋃ w, U w :=
    fun w hw ↦ mem_iUnion.mpr ⟨⟨w,hw⟩,mem_ball_self (half_pos hd)⟩
  obtain ⟨s,hs⟩ := (compact_output hk).elim_finite_subcover U (fun _ ↦ isOpen_ball) hc
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  let z := fun i ↦ (e i).val.val
  have hz (i : Fin n) : z i ∈ outputSet ℓ := (e i).val.property
  have hex (i : Fin n) := output_bump (output_domain hb (hz i)).1
    (output_domain hb (hz i)).2 hd (min_le_right _ _)
  choose b h₁ h₂ using hex
  refine ⟨n,z,b,?_,?_⟩
  · intro i
    exact ⟨hz i,⟨(h₁ i).smooth,(h₁ i).compact,(h₁ i).range,
      (h₁ i).support.trans (closedBall_subset_closedBall (min_le_left _ _)),
      (h₁ i).spatial,(h₁ i).angle,(h₁ i).center⟩⟩
  intro w hw
  obtain ⟨u,hu⟩ := mem_iUnion.mp (hs hw)
  obtain ⟨hus,hwu⟩ := mem_iUnion.mp hu
  let i := e.symm ⟨u,hus⟩
  have hw' : w ∈ ball (z i) (δ/2) := by
    simpa only [i,z,U,Equiv.apply_symm_apply] using hwu
  have hl : b i w*b i w ≤ ∑ j, b j w*b j w :=
    Finset.single_le_sum (f := fun j ↦ b j w*b j w)
      (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  simpa only [h₂ i w hw',mul_one] using hl

#print axioms compact_output
#print axioms output_domain
#print axioms output_angle
#print axioms output_bump
#print axioms finite_outputs

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
