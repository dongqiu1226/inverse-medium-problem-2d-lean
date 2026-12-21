import Mathlib

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
To lift a limit from a weaker norm, minimize the Hilbert norm of
nearby approximants. The parallelogram identity forces strong
convergence after convexification. No weak sequential compactness
or selection of a converging subsequence in the stronger norm is used.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Filter Set
open scoped Topology
set_option maxHeartbeats 1200000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {G : X → Y → Prop} {z : X} {B : ℝ}

def Near (G : X → Y → Prop) (z : X) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x y, G x y ∧ dist x z < ε ∧ ‖y‖^2 ≤ B

def Mid (G : X → Y → Prop) : Prop :=
  ∀ x y x' y', G x y → G x' y' →
    G ((1/2:ℝ) • (x+x')) ((1/2:ℝ) • (y+y'))

def costs (G : X → Y → Prop) (z : X) (ε : ℝ) : Set ℝ :=
  {s | ∃ x y, G x y ∧ dist x z < ε ∧ ‖y‖^2 = s}

def levels (G : X → Y → Prop) (z : X) : Set ℝ :=
  {d | ∃ ε : ℝ, 0 < ε ∧ sInf (costs G z ε) = d}

omit [NormedSpace ℝ X] [InnerProductSpace ℝ Y] in
theorem costs_bdd (G : X → Y → Prop) (z : X) (ε : ℝ) : BddBelow (costs G z ε) := by
  refine ⟨0,?_⟩
  rintro s ⟨x,y,_,_,rfl⟩
  exact sq_nonneg _

omit [NormedSpace ℝ X] [InnerProductSpace ℝ Y] in
theorem Near.approx (h : Near G z B) (ε : ℝ) (hε : 0 < ε) :
    ∃ x y, G x y ∧ dist x z < ε ∧ ‖y‖^2 < sSup (levels G z) + ε := by
  have hb : BddAbove (levels G z) := by
    refine ⟨B,?_⟩
    rintro d ⟨δ,hδ,rfl⟩
    obtain ⟨x,y,hg,hx,hy⟩ := h δ hδ
    exact (csInf_le (costs_bdd G z δ) ⟨x,y,hg,hx,rfl⟩).trans hy
  obtain ⟨x,y,hg,hx,_⟩ := h ε hε
  have hn : (costs G z ε).Nonempty := ⟨_,x,y,hg,hx,rfl⟩
  have hu : sInf (costs G z ε) ≤ sSup (levels G z) := le_csSup hb ⟨ε,hε,rfl⟩
  obtain ⟨s,⟨u,v,hg',hu',rfl⟩,hv⟩ := exists_lt_of_csInf_lt hn (hu.trans_lt
    (lt_add_of_pos_right _ hε))
  exact ⟨u,v,hg',hu',hv⟩

theorem midpoint_close {x y z : X} {ε : ℝ} (hx : dist x z < ε) (hy : dist y z < ε) :
    dist ((1/2:ℝ) • (x+y)) z < ε := by
  rw [dist_eq_norm] at hx hy ⊢
  rw [show (1/2:ℝ) • (x+y) - z = (1/2:ℝ) • ((x-z)+(y-z)) by module,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith [norm_add_le (x-z) (y-z)]

theorem minimizing_close (hm : Mid G) (z : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y x' y', G x y → G x' y' →
      dist x z < δ → dist x' z < δ →
      ‖y‖^2 < sSup (levels G z)+δ → ‖y'‖^2 < sSup (levels G z)+δ → dist y y' < ε := by
  let d := ε^2/8
  have hd : 0 < d := by unfold d; positivity
  have hn : (levels G z).Nonempty := ⟨_,1,zero_lt_one,rfl⟩
  obtain ⟨l,⟨r,hr,rfl⟩,hl⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ hd)
  refine ⟨min d r,lt_min hd hr,?_⟩
  intro x y a b h₁ h₂ hx ha hy hb
  have hp := midpoint_close (hx.trans_le (min_le_right _ _)) (ha.trans_le (min_le_right _ _))
  have hk := csInf_le (costs_bdd G z r)
    (show ‖(1/2:ℝ) • (y+b)‖^2 ∈ costs G z r from ⟨_,_,hm _ _ _ _ h₁ h₂,hp,rfl⟩)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)] at hk
  rw [dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  have hδ := min_le_left d r
  unfold d at *
  linarith only [parallelogram_law_with_norm ℝ y b,hk,hl,hy,hb,hδ]

theorem strong_lift [CompleteSpace Y] (hm : Mid G) (h : Near G z B) :
    ∃ (x : ℕ → X) (y : ℕ → Y) (v : Y),
      (∀ i, G (x i) (y i)) ∧ Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 v) := by
  let t := fun i : ℕ => 1 / ((i:ℝ)+1)
  have ht (i : ℕ) : 0 < t i := by unfold t; positivity
  have hz : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x y hg hx hy using fun i => h.approx (t i) (ht i)
  have hc : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := minimizing_close hm z ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds hδ))
    refine ⟨N,?_⟩
    intro i hi j hj
    exact H _ _ _ _ (hg i) (hg j) ((hx i).trans (hN i hi)) ((hx j).trans (hN j hj))
      ((hy i).trans (by gcongr; exact hN i hi)) ((hy j).trans (by gcongr; exact hN j hj))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x,y,v,hg,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun i => dist_nonneg) (fun i => (hx i).le) hz),hv⟩

#print axioms costs_bdd
#print axioms Near.approx
#print axioms midpoint_close
#print axioms minimizing_close
#print axioms strong_lift
end Helmholtz.P1S5Gain
end
