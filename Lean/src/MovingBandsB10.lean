import AlignedB9
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter MeasureTheory Helmholtz.Data
open scoped Topology
open Smoothing (Close)
set_option maxHeartbeats 2200000

private theorem mean_compare {K r : ℝ} {f g : ℝ → ℝ} (hK : 0 < K)
    (hf : ContinuousOn f (Data.band K)) (hg : ContinuousOn g (Data.band K))
    (h : ∀ k ∈ Data.band K, f k - g k ≤ r) :
    mean f K - mean g K ≤ r := by
  have h' := mean_le (e := fun k => f k - g k) hK
    ((hf.sub hg).integrableOn_compact isCompact_Icc) h
  unfold mean at h' ⊢
  unfold Data.band at h' ⊢
  dsimp only at h'
  rw [integral_sub (μ := volume.restrict (Icc (K/2) K)) (hf.integrableOn_compact isCompact_Icc)
    (hg.integrableOn_compact isCompact_Icc),mul_sub] at h'
  exact h'

private theorem pair_norm {E : Type*} [NormedAddCommGroup E] {x y z w : E}
    {r : ℝ} (hx : ‖x-z‖ < r/2) (hy : ‖y-w‖ < r/2) :
    |‖x-y‖ - ‖z-w‖| ≤ r := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show x-y-(z-w) = x-z-(y-w) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

variable {S U : Set Medium} {F : Forward}

/-- The accuracy and frequency band can vary arbitrarily. The choice for
each medium works with every other medium and every point of that band. -/
def MovingBands (S U : Set Medium) (F : Forward) : Prop :=
  ∀ K r : ℕ → ℝ, (∀ i, 2 ≤ K i) → (∀ i, 0 < r i) →
  ∃ u : ℕ → S → Medium, (∀ i a, u i a ∈ U ∧ Close 4 (r i) (u i a).n a.val.n) ∧
    ∀ i (a b : S),
      |energyError (u i a) (u i b) - energyError a.val b.val| ≤ r i ∧
      |uniformError (u i a) (u i b) - uniformError a.val b.val| ≤ r i ∧
      (∀ k ∈ Data.band (K i),
        |mismatch F (u i a) (u i b) k - mismatch F a.val b.val k| ≤ r i) ∧
      |mean (mismatch F (u i a) (u i b)) (K i) -
        mean (mismatch F a.val b.val) (K i)| ≤ r i ∧
      |maximum (mismatch F (u i a) (u i b)) (Data.band (K i)) -
        maximum (mismatch F a.val b.val) (Data.band (K i))| ≤ r i

theorem AllBands.moving (h : AllBands S U F) : MovingBands S U F := by
  intro K r hk hr
  obtain ⟨v,hv,hw⟩ := h
  have select (i : ℕ) (a : S) :
      ∃ x ∈ U, Close 4 (r i) x.n a.val.n ∧ energyError x a.val < r i/2 ∧
        uniformError x a.val < r i/2 ∧ ContinuousOn (F x) (Data.band (K i)) ∧
        ContinuousOn (F a.val) (Data.band (K i)) ∧
        ∀ k ∈ Data.band (K i), mismatch F x a.val k < r i/2 := by
    obtain ⟨L,_,hL⟩ := hw _ (hk i)
    obtain ⟨hs,hx,hy⟩ := hL a
    obtain ⟨hu,he,ht,hj⟩ := hv a
    have e : Tendsto (fun j => energyError (v a j) a.val) atTop (𝓝 0) := by
      simpa only [energyError,sub_self,norm_zero] using (he.sub_const a.val.l2).norm
    have t : Tendsto (fun j => uniformError (v a j) a.val) atTop (𝓝 0) := by
      simpa only [uniformError,sub_self,norm_zero] using (ht.sub_const a.val.linf).norm
    have l : Tendsto (fun j => L * uniformError (v a j) a.val) atTop (𝓝 0) := by
      simpa only [mul_zero] using t.const_mul L
    have hp := half_pos (hr i)
    obtain ⟨j,h₁,h₂,h₃,h₄⟩ := ((hj _ (hr i)).and ((e.eventually (gt_mem_nhds hp)).and
      ((t.eventually (gt_mem_nhds hp)).and (l.eventually (gt_mem_nhds hp))))).exists
    exact ⟨_,hu j,h₁,h₂,h₃,hx j,hs,fun _ h => (hy j _ h).trans_lt h₄⟩
  choose u hu hj he ht hx hs hy using select
  refine ⟨u,fun i a => ⟨hu i a,hj i a⟩,?_⟩
  intro i a b
  let f := mismatch F (u i a) (u i b)
  let g := mismatch F a.val b.val
  have cf : ContinuousOn f (Data.band (K i)) := ((hx i a).sub (hx i b)).norm
  have cg : ContinuousOn g (Data.band (K i)) := ((hs i a).sub (hs i b)).norm
  have p : ∀ k ∈ Data.band (K i), |f k - g k| ≤ r i :=
    fun k h => pair_norm (hy i a k h) (hy i b k h)
  have hp : 0 < K i := by linarith [hk i]
  refine ⟨pair_norm (he i a) (he i b),pair_norm (ht i a) (ht i b),p,?_,?_⟩
  · apply abs_sub_le_iff.mpr
    exact ⟨mean_compare hp cf cg (fun k h => (abs_sub_le_iff.mp (p k h)).1),
      mean_compare hp cg cf (fun k h => (abs_sub_le_iff.mp (p k h)).2)⟩
  have ne : (Data.band (K i)).Nonempty := nonempty_Icc.mpr (by linarith : K i/2 ≤ K i)
  have bf := (isCompact_Icc.image_of_continuousOn cf).bddAbove
  have bg := (isCompact_Icc.image_of_continuousOn cg).bddAbove
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    apply (max_le_iff ne bf).mpr
    intro k h
    exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (p k h)).1).trans
      (add_le_add_right (le_csSup bg (mem_image_of_mem g h)) _)
  apply sub_le_iff_le_add.mpr
  apply (max_le_iff ne bg).mpr
  intro k h
  exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (p k h)).2).trans
    (add_le_add_right (le_csSup bf (mem_image_of_mem f h)) _)

#print axioms AllBands.moving
end Helmholtz.Simple.Diff.Regularization
end
