import NextB1Survey

/-! A first contact with any intermediate circle is reached on a
straight line. The segment formula uses only this free piece. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components)
open Helmholtz.Paper.Stationary.Critical (Reaches Segment)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2600000

variable {n : Medium} {b R D t : ℝ} {x y v : Plane} {Z : Orbit}

theorem exterior_affine (hz : solution n x v Z) (ht : 0 ≤ t)
    (ho : ∀ u ∈ Icc 0 t, 1 < ‖(Z u).1‖) : (Z t).1 = x + t • v := by
  have hv (u : ℝ) (hu : u ∈ Icc 0 t) : (Z u).2 = v := by
    have hd : ∀ s ∈ uIcc (0:ℝ) u, HasDerivAt (fun z => (Z z).2) 0 s := by
      rw [uIcc_of_le hu.1]
      intro s hs
      have hh := (components hz s).2
      rw [exterior_acceleration n (ho s ⟨hs.1,hs.2.trans hu.2⟩),neg_zero] at hh
      exact hh
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_const.intervalIntegrable _ _)
    simpa [hz.1,eq_comm,sub_eq_zero] using he
  have hd : ∀ u ∈ uIcc (0:ℝ) t, HasDerivAt (fun s => (Z s).1) v u := by
    rw [uIcc_of_le ht]
    intro u hu
    exact hv u hu ▸ (components hz u).1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_const.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const,sub_zero,hz.1] at he
  exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)

theorem first_radius (hz : solution n x v Z) (hx : R < ‖x‖) (hy : ‖(Z 1).1‖ < R) :
    ∃ u ∈ Ioo (0:ℝ) 1, ‖(Z u).1‖ = R ∧ ∀ t ∈ Icc 0 u, R ≤ ‖(Z t).1‖ := by
  let g := fun t => ‖(Z t).1‖
  have hc : Continuous g := (continuous_iff_continuousAt.mpr
    (fun t => (components hz t).1.continuousAt)).norm
  have h₀ : R < g 0 := by simpa [g,hz.1] using hx
  have h₁ : g 1 < R := hy
  have hK : IsCompact (Icc (0:ℝ) 1 ∩ g ⁻¹' {R}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show R ∈ Icc (g 1) (g 0) from ⟨h₁.le,h₀.le⟩)
  obtain ⟨u,⟨hu,heq⟩,hmin⟩ := hK.exists_isLeast ⟨t,ht,he⟩
  change g u = R at heq
  refine ⟨u,⟨hu.1.lt_of_ne (by intro h; rw [← h] at heq; exact h₀.ne' heq),
    hu.2.lt_of_ne (by intro h; rw [h] at heq; exact h₁.ne heq)⟩,heq,?_⟩
  intro s hs
  change R ≤ g s
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hs.1 hc.continuousOn
    (show R ∈ Icc (g s) (g 0) from ⟨h.le,h₀.le⟩)
  have hl : u ≤ r := hmin ⟨⟨hr.1,hr.2.trans (hs.2.trans hu.2)⟩,hr'⟩
  exact h.ne ((congrArg g (le_antisymm hs.2 (hl.trans hr.2))).trans heq)

theorem ValidPair.part (h : ValidPair n b x y) (ht : t ∈ Icc (0:ℝ) 1) :
    distance n x (path n x y t) = t * distance n x y := by
  have hp : ValidPair n b x (path n x y t) := ⟨h.simple,h.left,h.inside ht⟩
  have hz := hp.eq (scale_orbit h.sol t) (by simp [path,rescaleOrbit])
  rw [distance,velocity,hz,rescaleOrbit,mul_zero,h.sol.1,initialSpeed,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht.1,mul_left_comm]
  rfl

theorem ValidPair.last_part (h : ValidPair n b x y) (ht : t ∈ Icc (0:ℝ) 1) :
    distance n y (path n x y t) = (1-t) * distance n x y := by
  have hm := h.flip.part (t:=1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [path,h.reverse,back,sub_sub_cancel,← h.symmetric] at hm
  exact hm

theorem ValidPair.free_start (h : ValidPair n b x y) (he : x ≠ y)
    (ht : 0 ≤ t) (ho : ∀ u ∈ Icc 0 t, 1 < ‖path n x y u‖) :
    path n x y t = x + (t * distance n x y) • axis n x y := by
  rw [axis,mul_smul,smul_inv_smul₀ (h.positive he).ne']
  exact exterior_affine h.sol ht ho

#print axioms first_radius
#print axioms ValidPair.last_part
end Helmholtz.Simple.Upper.Incoming.Boundary
end
