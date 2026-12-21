import ScPolygons

/-!
Lemma 4.2, lines 880–889. A uniform defect bound for the
integral equation at every real time in [0,1]. One-cell
velocity errors accumulate against elapsed time. No assumption
of a lower bound for a shrinking time interval is needed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {L j : ℕ} {s t η : ℝ} {z : ℕ → V} {F : ℝ → V}

def velocity (L : ℕ) (z : ℕ → V) (j : ℕ) := (L:ℝ) • (z (j+1) - z j)

def trajectoryError (x : ℝ → V) (F : ℝ → V) (a : V) (t : ℝ) :=
  x t - a - ∫ u in (0:ℝ)..t, F u

theorem cell_defect (hl : 0 < L) (hj : j < L)
    (hc : Continuous F) (ht : t ∈ Icc (grid L j) (grid L (j+1)))
    (hb : ∀ u ∈ Icc (grid L j) (grid L (j+1)), ‖velocity L z j - F u‖ ≤ η) :
    ‖trajectoryError (polygon L z) F (z 0) t -
      trajectoryError (polygon L z) F (z 0) (grid L j)‖ ≤ η*(t-grid L j) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (grid L j)) (hc.intervalIntegrable (grid L j) t)
  have hdiff : trajectoryError (polygon L z) F (z 0) t -
      trajectoryError (polygon L z) F (z 0) (grid L j) =
      ∫ u in grid L j..t, velocity L z j - F u := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hc.intervalIntegrable _ _),intervalIntegral.integral_const]
    unfold trajectoryError
    rw [polygon_cell hl z hj ht,polygon_node hl z hj.le,← hadd,
      velocity,smul_smul,mul_comm (t-grid L j)]
    abel
  rw [hdiff]
  have hu : ∀ u ∈ uIoc (grid L j) t, ‖velocity L z j - F u‖ ≤ η := by
    rw [uIoc_of_le ht.1]
    exact fun u h ↦ hb u ⟨h.1.le,h.2.trans ht.2⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr ht.1)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hu

theorem polygon_defect (hl : 0 < L) (hc : Continuous F)
    (hb : ∀ i < L, ∀ u ∈ Icc (grid L i) (grid L (i+1)),
      ‖velocity L z i - F u‖ ≤ η)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖trajectoryError (polygon L z) F (z 0) t‖ ≤ η*t := by
  let e := trajectoryError (polygon L z) F (z 0)
  have step (i : ℕ) (hi : i < L) (u : ℝ) (hu : u ∈ Icc (grid L i) (grid L (i+1)))
      (hprev : ‖e (grid L i)‖ ≤ η*grid L i) : ‖e u‖ ≤ η*u := by
    have hx := cell_defect hl hi hc hu (hb i hi)
    exact (norm_le_norm_sub_add (e u) (e (grid L i))).trans
      ((add_le_add hx hprev).trans_eq (by ring))
  have node (i : ℕ) (hi : i ≤ L) : ‖e (grid L i)‖ ≤ η*grid L i := by
    induction i with
    | zero =>
      unfold e trajectoryError
      rw [polygon_node hl z hi,grid_zero]
      simp
    | succ i ih =>
      exact step i hi _ ⟨grid_order L (Nat.le_succ _),le_rfl⟩ (ih (Nat.le_of_succ_le hi))
  obtain ⟨j,hj,hc'⟩ := grid_exists hl ht
  exact step j hj t hc' (node _ hj.le)


def retained (Y : V → V) (d ε T : ℝ) (L : ℕ) (a b : V) : Prop :=
  ‖a-b + (T/(L:ℝ)) • Y b‖ ≤ discardDist d ε

def accumulated (d ε T : ℝ) := (T+d)*(6*d+3*ε)

variable {Y : V → V} {d ε T K ρ : ℝ}

omit [CompleteSpace V] in
theorem edge_velocity (hl : 0 < L) (hd : 0 < d) (he : 0 ≤ ε)
    (hn : (L:ℝ)*d ≤ T+d)
    (h : retained Y d ε T L (z j) (z (j+1))) :
    ‖velocity L z j - T • Y (z (j+1))‖ ≤ accumulated d ε T := by
  have hc : ((L:ℝ) * (T/L)) = T := by
    have hp : (L:ℝ) ≠ 0 := by positivity
    field_simp
  have ht : velocity L z j - T • Y (z (j+1)) =
      -((L:ℝ) • (z j - z (j+1) + (T/L) • Y (z (j+1)))) := by
    rw [velocity,smul_add,smul_smul,hc,smul_sub,smul_sub]
    abel
  rw [ht,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ) < L)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ L)).trans ?_
  rw [discardDist,accumulated]
  convert mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 6*d+3*ε) using 1
  ring

omit [CompleteSpace V] in
theorem retained_difference (hl : 0 < L) (hd : 0 < d) (he : 0 ≤ ε)
    (ht : 0 ≤ T) (hn : (L:ℝ)*d ≤ T+d)
    (hedge : ∀ i < L, retained Y d ε T L (z i) (z (i+1)))
    (hy : ∀ i ≤ L, ‖Y (z i)‖ ≤ K) (i : ℕ) (hi : i < L) :
    ‖z (i+1)-z i‖ ≤ (accumulated d ε T + T*K) / L := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < L),mul_comm]
  have h := (norm_le_norm_sub_add (velocity L z i) (T • Y (z (i+1)))).trans
    (add_le_add (edge_velocity hl hd he hn (hedge i hi))
      (show ‖T • Y (z (i+1))‖ ≤ T*K from by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (hy (i+1) hi) ht))
  rwa [velocity,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ) < L)] at h

omit [CompleteSpace V] in
theorem retained_lipschitz (hl : 0 < L) (hd : 0 < d) (he : 0 ≤ ε)
    (ht : 0 ≤ T) (hn : (L:ℝ)*d ≤ T+d)
    (hedge : ∀ i < L, retained Y d ε T L (z i) (z (i+1)))
    (hy : ∀ i ≤ L, ‖Y (z i)‖ ≤ K) (hs : s ∈ Icc (0:ℝ) 1)
    (ht' : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    ‖polygon L z t - polygon L z s‖ ≤ (accumulated d ε T + T*K)*(t-s) := by
  have h := polygon_lip hl (retained_difference hl hd he ht hn hedge hy) hs ht' hst
  have hc : (L:ℝ) * ((accumulated d ε T + T*K)/L) = accumulated d ε T + T*K := by
    have hp : (L:ℝ) ≠ 0 := by positivity
    field_simp
  rwa [hc] at h

theorem retained_integral (hl : 0 < L) (hd : 0 < d) (he : 0 ≤ ε)
    (ht : 0 ≤ T) (hn : (L:ℝ)*d ≤ T+d)
    (hedge : ∀ i < L, retained Y d ε T L (z i) (z (i+1)))
    (hy : ∀ i ≤ L, ‖Y (z i)‖ ≤ K)
    (hY : Continuous Y)
    (hosc : ∀ i ≤ L, ∀ w, ‖w-z i‖ ≤ (accumulated d ε T + T*K)/L →
      ‖Y (z i)-Y w‖ ≤ ρ) (ht' : t ∈ Icc (0:ℝ) 1) :
    ‖trajectoryError (polygon L z) (fun s ↦ T • Y (polygon L z s)) (z 0) t‖ ≤
      (accumulated d ε T + T*ρ)*t := by
  refine polygon_defect hl (continuous_const.smul (hY.comp (polygon_continuous _ _))) ?_ ht'
  intro i hi u hu
  have hb := cell_right hl (retained_difference hl hd he ht hn hedge hy) hi hu
  have hw := hosc (i+1) hi _ hb
  refine (show ‖_ - _‖ ≤ ‖velocity L z i - T • Y (z (i+1))‖ +
    ‖T • Y (z (i+1)) - T • Y (polygon L z u)‖ from by
      simpa [dist_eq_norm] using dist_triangle (velocity L z i) (T • Y (z (i+1)))
        (T • Y (polygon L z u))).trans
    (add_le_add (edge_velocity hl hd he hn (hedge i hi)) ?_)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hw ht

#print axioms cell_defect
#print axioms polygon_defect
#print axioms edge_velocity
#print axioms retained_difference
#print axioms retained_lipschitz
#print axioms retained_integral

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
