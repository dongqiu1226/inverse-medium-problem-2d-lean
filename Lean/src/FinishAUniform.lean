import FinishAProducts

/-! Uniformity in the moving chart. Only the values with parameter
in K need compact phase support. No support or derivative bound on
the complement of K is used. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {h C R : ℝ} {N : ℕ} {a : Index → Pair → ℝ} {K : Set Index}

theorem InRange.norm (r : InRange h) : ‖scalePhase h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [scalePhase_apply,Prod.norm_def,norm_smul,Real.norm_of_nonneg (unit_pos r.1).le,one_mul]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) r.size).trans (norm_fst_le z))
    (norm_snd_le z)

theorem InRange.contract (r : InRange h) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : Pair → V} (hf : ContDiff ℝ ∞ f) (j : ℕ) (z : Pair) :
    ‖iteratedFDeriv ℝ j (f ∘ scalePhase h) z‖ ≤
      ‖iteratedFDeriv ℝ j f (scalePhase h z)‖ := by
  rw [(scalePhase h).iteratedFDeriv_comp_right (contDiff_infty.mp hf j) z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) r.norm)

def FixedJets (N : ℕ) (C : ℝ) (f : Pair → ℝ) :=
  ∀ i ≤ N, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ C

theorem chart_jets (hk : IsCompact K) (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hl : ∀ y ∈ K, Limited R (a y)) (N : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ y ∈ K, FixedJets N C (a y) := by
  obtain ⟨D,hD,hu⟩ := P1S4Budget.uniform_outer isOpen_univ
    (hk.prod (isCompact_closedBall (0:Pair) R)) (subset_univ _) ha.contDiffOn N
  have hd := zero_lt_one.trans_le hD
  have hn : 1 ≤ (N.factorial : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos N))
  refine ⟨N.factorial * D,one_le_mul_of_one_le_of_one_le hn hD,?_⟩
  intro y hy j hj z
  by_cases hz : z ∈ tsupport (a y)
  · let f : Pair → Index × Pair := fun x => (y,x)
    have hi : JetBound (fun x : Pair => x) N 1 := by
      have h := phase_jets (N:=N) (C:=1) le_rfl (h:=1) one_pos
        (InRange.size (h:=1) ⟨one_pos,le_rfl⟩)
      rwa [show (scalePhase 1 : Pair → Pair) = fun x => x by
        funext x; rw [scalePhase_apply,unit,Real.one_rpow,one_smul]] at h
    have hf : JetBound f N 1 := (constant_jet le_rfl N y).pair hi
    have hz' : z ∈ closedBall (0:Pair) R := by
      refine closure_minimal ?_ isClosed_closedBall hz
      intro w hw
      rw [mem_closedBall,dist_zero_right]
      exact le_of_not_gt fun he => hw ((hl y hy).vanish _ he)
    have he := norm_iteratedFDerivWithin_comp_le ha.contDiffOn hf.smooth.contDiffOn
      (n:=j) (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))
      uniqueDiffOn_univ uniqueDiffOn_univ (mapsTo_univ _ _) (mem_univ z)
      (fun i hi' => hu i (hi'.trans hj) (f z) ⟨hy,hz'⟩) (D:=1)
      (fun i hi' hi'' => by
        rw [iteratedFDerivWithin_univ,one_pow]
        exact hf.jets z i hi' (hi''.trans hj))
    rw [iteratedFDerivWithin_univ,one_pow,mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.factorial_le hj) hd.le)
  have he : iteratedFDeriv ℝ j (a y) z = 0 := by
    by_contra hn
    exact hz (support_iteratedFDeriv_subset (𝕜:=ℝ) (f:=a y) j hn)
  rw [he,norm_zero]
  positivity

theorem elliptic_jets {m : ℝ → Plane → ℝ} (q : Elliptic m) (N : ℕ) :
    ∃ B > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x,
      ‖iteratedFDeriv ℝ j (P1S4Local.zoom (m h) 0 (unit h)) x‖ ≤ B := by
  induction N with
  | zero => exact ⟨1,one_pos,Eventually.of_forall fun _ j hj hk => by omega⟩
  | succ N ih =>
    obtain ⟨D,hD,hd⟩ := ih
    obtain ⟨C,hC,hc⟩ := q.bounded (N+1) (by omega)
    refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
    filter_upwards [hd,hc] with h u v j hj hk x
    rcases Nat.eq_or_lt_of_le hk with rfl | hi
    · exact (v x).trans (le_max_left _ _)
    exact (u j hj (by omega) x).trans (le_max_right _ _)

end Helmholtz.StaticConstruction.Standard.Fixed
end
