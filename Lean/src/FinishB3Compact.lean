import FinishB3Algebra

/-! A fixed smooth operation is bounded with its derivatives on a
compact subset of its domain. The neighbourhoods can be chosen
independently at the two arguments in a divided difference. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2200000

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Set E} {f : ι → E → F} {β : ℝ} {n : ℕ}

theorem compact_lipschitz {g : E → F} (hk : IsCompact s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x) : Modulus 1 s (fun _ : ι => g) := by
  classical
  let U (a : ℝ) := interior {p : E × E | ‖g p.1-g p.2‖ ≤ a*‖p.1-p.2‖}
  have cover : s ×ˢ s ⊆ ⋃ a, U a := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases he : x = y
    · subst y
      obtain ⟨C,V,hV,hl⟩ := (hg x hx).exists_lipschitzOnWith
      refine mem_iUnion.mpr ⟨(C:ℝ),mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [prod_mem_nhds hV hV] with p hp
      simpa only [dist_eq_norm] using hl.dist_le_mul _ hp.1 _ hp.2
    let Q := fun p : E × E => ‖g p.1-g p.2‖ / ‖p.1-p.2‖
    have hx' : ContinuousAt (fun p : E × E => g p.1) (x,y) :=
      (hg x hx).continuousAt.comp continuousAt_fst
    have hy' : ContinuousAt (fun p : E × E => g p.2) (x,y) :=
      (hg y hy).continuousAt.comp continuousAt_snd
    have hp : 0 < ‖x-y‖ := norm_sub_pos_iff.mpr he
    have ht : ContinuousAt (fun p : E × E => ‖p.1-p.2‖) (x,y) :=
      (continuousAt_fst.sub continuousAt_snd).norm
    have hq : ContinuousAt Q (x,y) := (hx'.sub hy').norm.div ht hp.ne'
    refine mem_iUnion.mpr ⟨Q (x,y)+1,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ht.eventually (lt_mem_nhds hp),
      hq.eventually (gt_mem_nhds (lt_add_of_pos_right _ one_pos))] with p h₁ h₂
    exact ((div_lt_iff₀ h₁).mp h₂).le
  obtain ⟨t,ht⟩ := (hk.prod hk).elim_finite_subcover U (fun _ => isOpen_interior) cover
  refine ⟨∑ a ∈ t, |a|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro i x hx y hy
  obtain ⟨a,ha,hu⟩ := mem_iUnion₂.mp (ht (show (x,y) ∈ s ×ˢ s from ⟨hx,hy⟩))
  have hp : ‖g x-g y‖ ≤ a*‖x-y‖ :=
    interior_subset (s:={p : E × E | ‖g p.1-g p.2‖ ≤ a*‖p.1-p.2‖}) hu
  rw [Real.rpow_one]
  exact hp.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun a : ℝ => |a|) (fun _ _ => abs_nonneg _) ha)) (norm_nonneg _))

theorem compact_step {g : E → F} (hk : IsCompact s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Step β s (fun _ : ι => g) := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn g s from fun x hx => (hg x hx).continuousAt.continuousWithinAt)
  exact Size.weaken ⟨|A|,abs_nonneg _,fun _ x hx => (hA x hx).trans (le_abs_self _)⟩
    (compact_lipschitz hk hg) hb hu

theorem compact_jets {g : E → F} (hk : IsCompact s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ ∞ g x) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets n β s (fun _ : ι => g) := by
  refine ⟨fun _ x hx => contDiffAt_infty.mp (hg x hx) n,?_⟩
  intro j _
  apply compact_step hk _ hb hu
  intro x hx
  exact (contDiffAt_infty.mp (hg x hx) (1+j)).iteratedFDeriv_right (i:=j) (by simp)

theorem Jets.transform (h : Jets n β s f) (hs : IsOpen s) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hl : Modulus 1 s f) {K : Set F} (hk : IsCompact K) (hm : ∀ i, MapsTo (f i) s K)
    {g : F → G} (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) :
    Jets n β s (fun i x => g (f i x)) :=
  (compact_jets hk hg hb hu).compose hs hb h hl hm

theorem Jets.identity (hs : IsOpen s) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hd : Size s (fun _ : ι => id)) : Jets n β s (fun _ : ι => id) := by
  have h := hd.weaken ⟨1,zero_le_one,fun _ x _ y _ => by simp⟩ hb hu
  cases n with
  | zero => exact Jets.base (fun _ _ _ => contDiffAt_id) h
  | succ n =>
    exact Jets.raise hs h (Jets.constant _ (ContinuousLinearMap.id ℝ E))
      (fun _ x _ => hasFDerivAt_id (𝕜:=ℝ) x)

theorem Jets.ball (R : ℝ) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets n β (ball (0:E) R) (fun _ : ι => id) :=
  Jets.identity isOpen_ball hb hu ⟨|R|,abs_nonneg _,fun _ _ hx =>
    (mem_ball_zero_iff.mp hx).le.trans (le_abs_self _)⟩

theorem Jets.all_bounds (h : Jets n β s f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ x ∈ s, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ A := by
  induction n with
  | zero =>
    obtain ⟨A,hA,w⟩ := (h.bound 0 le_rfl).1
    refine ⟨A,hA,?_⟩
    intro i x hx j hj
    obtain rfl : j = 0 := by omega
    exact w i x hx
  | succ n ih =>
    obtain ⟨A,hA,w⟩ := ih h.down
    obtain ⟨B,hB,z⟩ := (h.bound _ le_rfl).1
    refine ⟨max A B,le_max_of_le_left hA,?_⟩
    intro i x hx j hj
    rcases hj.eq_or_lt with rfl|he
    · exact (z i x hx).trans (le_max_right _ _)
    exact (w i x hx j (by omega)).trans (le_max_left _ _)

theorem from_convex (hs : Convex ℝ s) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hr : ∀ i, ∀ x ∈ s, ContDiffAt ℝ n (f i) x)
    (h : ∀ j ≤ n, Size s (jet j f)) (ht : Modulus β s (jet n f)) :
    Jets n β s f := by
  refine ⟨hr,?_⟩
  intro j hj
  rcases hj.eq_or_lt with rfl|he
  · exact ⟨h _ le_rfl,ht⟩
  apply (h _ he.le).weaken _ hb hu
  apply Lips_of_size hs
  · intro i x hx
    have hc : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j (f i)) x :=
      (hr i x hx).iteratedFDeriv_right (by exact_mod_cast (show 1 + j ≤ n by omega))
    exact hc.differentiableAt one_ne_zero
  obtain ⟨A,hA,w⟩ := h (j+1) he
  refine ⟨A,hA,?_⟩
  intro i x hx
  simp only [first,jet]
  rw [norm_fderiv_iteratedFDeriv]
  exact w i x hx

theorem Jets.forget (h : Jets n β s f) : Jets n 0 s f :=
  ⟨h.regular,fun j hj => (h.bound j hj).1.step_zero⟩
end Helmholtz.Simple.Upper.Uniform
end
