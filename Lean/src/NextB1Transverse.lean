import NextB1ActualTube

/-! Strict transversality is deduced from the free exterior and
uniqueness of the geodesic ODE. An interior maximum on the observation
circle would force both endpoints to coincide with its tangent point. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2000000

variable {x y v : Plane} {n : Medium} {b t : ℝ} {Z : Orbit}

theorem no_tangent (hb : 1 < b) (hn : ContDiff ℝ 2 n.n)
    (hz : solution n x v Z) (hx : ‖x‖ ≤ b) (hy : ‖(Z 1).1‖ ≤ b)
    (he : x ≠ (Z 1).1) (ht : ‖(Z t).1‖ = b) :
    inner ℝ (Z t).1 (Z t).2 ≠ 0 := by
  intro ho
  let f : Orbit := fun s => ((Z t).1 + (s-t) • (Z t).2,(Z t).2)
  have hsq (s : ℝ) : ‖(f s).1‖^2 = b^2 + ‖(s-t) • (Z t).2‖^2 := by
    change ‖(Z t).1 + (s-t) • (Z t).2‖^2 = _
    rw [norm_add_sq_real,real_inner_smul_right,ho,ht]
    ring
  have hline (s : ℝ) : HasDerivAt f (geodesicField n (f s)) s := by
    have h₀ : b ≤ ‖(f s).1‖ :=
      le_of_sq_le_sq (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
    rw [geodesicField,exterior_acceleration n (hb.trans_le h₀),neg_zero]
    simpa only [f,one_smul] using
      ((((hasDerivAt_id' s).sub_const t).smul_const (Z t).2).const_add (Z t).1).prodMk
        (hasDerivAt_const s (Z t).2)
  have hZ := phase_uniqueness hn hz.2 hline (u:=t) (by simp [f])
  have eq (s : ℝ) (hs : ‖(Z s).1‖ ≤ b) : (Z s).1 = (Z t).1 := by
    rw [hZ] at hs
    have hv : ‖(s-t) • (Z t).2‖ = 0 := by
      have hl := pow_le_pow_left₀ (norm_nonneg _) hs 2
      rw [hsq] at hl
      nlinarith
    exact (congrArg (fun F : Orbit => (F s).1) hZ).trans
      (by simp [f,norm_eq_zero.mp hv])
  have hx' := eq 0 (by rw [hz.1]; exact hx)
  rw [hz.1] at hx'
  exact he (hx'.trans (eq 1 hy).symm)

theorem ValidPair.strict (h : ValidPair n b x y) (hb : 1 < b) (he : x ≠ y)
    (ht : t ∈ Ioo (0:ℝ) 1) : ‖path n x y t‖ < b := by
  apply (h.inside (Ioo_subset_Icc_self ht)).lt_of_ne
  intro hz
  let Z := link n x y
  have hm : IsLocalMax (fun s => ‖(Z s).1‖^2) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    change ‖path n x y s‖^2 ≤ ‖path n x y t‖^2
    rw [hz]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.inside hs) _
  have hu := hm.hasDerivAt_eq_zero (components h.sol t).1.norm_sq
  have hv := no_tangent hb h.simple.2.1 h.sol h.left
    ((congrArg norm h.connected.2).trans_le h.right) (he.trans_eq h.connected.2.symm) hz
  exact hv ((mul_eq_zero.mp hu).resolve_left (by norm_num))

theorem ValidPair.inward (h : ValidPair n b x y) (hb : 1 < b) (he : x ≠ y)
    (hx : ‖x‖ = b) : inner ℝ x (velocity n x y) < 0 := by
  have hv := no_tangent hb h.simple.2.1 h.sol h.left
    ((congrArg norm h.connected.2).trans_le h.right) (he.trans_eq h.connected.2.symm)
      (t:=0) (by rw [h.sol.1]; exact hx)
  rw [h.sol.1] at hv
  apply lt_of_le_of_ne _ hv
  by_contra! hpos
  have hd := (components h.sol 0).1.norm_sq.neg
  rw [h.sol.1] at hd
  obtain ⟨r,hr,hu⟩ := initial_descent hd (neg_neg_of_pos (mul_pos (by norm_num) hpos))
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr zero_lt_one)
  have h₁ := hu s ⟨hs,(lt_min_iff.mp hs').1⟩
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (h.inside (t:=s)
    ⟨hs.le,(lt_min_iff.mp hs').2.le⟩) 2
  change -‖path n x y s‖^2 < -‖path n x y 0‖^2 at h₁
  rw [h.start,hx] at h₁
  linarith

#print axioms ValidPair.strict
#print axioms ValidPair.inward
end Helmholtz.Simple.Upper.Incoming.Boundary
end
