import EscapeGraph

/-!
Lemma 4.8 and the annulus decomposition in the proof of Proposition 4.1.
Class C. Source identification for the latter step is line 1294 in the
working copy. A finite telescoping partition works even at zeros of φ
and avoids extending a quotient by zero.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph
open Set Metric
open scoped ContDiff

theorem support_product (f g : Plane → ℂ) :
    tsupport (fun x => f x * g x) ⊆ tsupport f ∩ tsupport g := by
  refine closure_minimal ?_ (isClosed_closure.inter isClosed_closure)
  intro x hx
  change f x * g x ≠ 0 at hx
  exact ⟨subset_closure (left_ne_zero_of_mul hx), subset_closure (right_ne_zero_of_mul hx)⟩

theorem support_residual {f g : Plane → ℂ} {U : Set Plane}
    (ho : IsOpen U) (hone : ∀ x ∈ U, g x = 1) :
    tsupport (fun x => f x * (1-g x)) ⊆ tsupport f \ U := by
  refine closure_minimal ?_ (isClosed_closure.inter ho.isClosed_compl)
  intro x hx
  change f x * (1-g x) ≠ 0 at hx
  refine ⟨subset_closure (left_ne_zero_of_mul hx),?_⟩
  intro h
  exact hx (by simp [hone x h])

/-- Assign one smooth piece at a time, multiplying the residual by
1-b at each step. The support of each piece stays inside the original
support, including at every boundary of the cover. -/
theorem allocate {ι : Type*}
    (U : ι → Set Plane) (b : ι → Plane → ℂ)
    (ho : ∀ i, IsOpen (U i))
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hone : ∀ i x, x ∈ U i → b i x = 1)
    (s : Finset ι) (φ : Plane → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (cov : ∀ x ∈ tsupport φ, ∃ j ∈ s, x ∈ U j) :
    ∃ ψ : ι → Plane → ℂ,
      (∀ j ∈ s, ContDiff ℝ ∞ (ψ j) ∧ tsupport (ψ j) ⊆ tsupport φ ∩ tsupport (b j)) ∧
        ∀ x, φ x = ∑ j ∈ s, ψ j x := by
  classical
  induction s using Finset.induction_on generalizing φ with
  | empty =>
    refine ⟨fun _ _ => 0,by simp,?_⟩
    intro x
    rw [Finset.sum_empty]
    by_contra h
    obtain ⟨j,hj,_⟩ := cov x (subset_closure h)
    exact Finset.notMem_empty j hj
  | @insert i s hi ih =>
    let r := fun x => φ x * (1-b i x)
    have hr : ContDiff ℝ ∞ r := hφ.mul (contDiff_const.sub (hb i))
    have hs : tsupport r ⊆ tsupport φ \ U i := support_residual (ho i) (hone i)
    have hcov (x : Plane) (hx : x ∈ tsupport r) : ∃ j ∈ s, x ∈ U j := by
      obtain ⟨j,hj,hu⟩ := cov x (hs hx).1
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact ((hs hx).2 hu).elim
      · exact ⟨j,h,hu⟩
    obtain ⟨ψ,hψ,hsum⟩ := ih r hr hcov
    let z := fun j => if j = i then (fun x => φ x * b i x) else ψ j
    have hstay (j : ι) (hj : j ∈ s) : z j = ψ j :=
      if_neg (show j ≠ i from fun h => hi (h ▸ hj))
    refine ⟨z,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        rw [show z i = fun x => φ x * b i x by simp [z]]
        exact ⟨hφ.mul (hb i),support_product _ _⟩
      · rw [hstay j h]
        refine ⟨(hψ j h).1,?_⟩
        intro x hx
        obtain ⟨hx₁,hx₂⟩ := (hψ j h).2 hx
        exact ⟨(hs hx₁).1,hx₂⟩
    · intro x
      have he : (∑ j ∈ s, z j x) = ∑ j ∈ s, ψ j x :=
        Finset.sum_congr rfl fun j hj => by rw [hstay j hj]
      rw [Finset.sum_insert hi,he,← hsum]
      simp only [z,if_true,r]
      ring


def openShell (σ : ℝ) : Set Plane :=
  {ξ | 1 < ‖σ • ξ‖ ∧ ‖σ • ξ‖ < 2}

set_option maxHeartbeats 600000 in
theorem shell_bump {x : Plane} (hx : x ≠ 0) :
    ∃ (σ : ℝ) (U : Set Plane) (b : Plane → ℂ), 0 < σ ∧
      IsOpen U ∧ x ∈ U ∧ ContDiff ℝ ∞ b ∧
      (∀ y ∈ U, b y = 1) ∧ tsupport b ⊆ openShell σ := by
  have hpos := norm_pos_iff.mpr hx
  let σ := (3/2 : ℝ) / ‖x‖
  have hs : 0 < σ := by unfold σ; positivity
  have ho : IsOpen (openShell σ) := by
    have h : Continuous (fun y : Plane => ‖σ • y‖) :=
      ((continuous_id : Continuous (id : Plane → Plane)).const_smul σ).norm
    exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)
  have hmem : x ∈ openShell σ := by
    change 1 < ‖σ • x‖ ∧ ‖σ • x‖ < 2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    unfold σ
    rw [div_mul_cancel₀ _ hpos.ne']
    norm_num
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho x hmem
  let b : ContDiffBump x := ⟨r/3,r/2,by positivity,by linarith⟩
  let z := fun y : Plane => (b y : ℂ)
  refine ⟨σ,ball x b.rIn,z,hs,isOpen_ball,mem_ball_self b.rIn_pos,?_,?_,?_⟩
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · intro y hy
    change (b y : ℂ) = 1
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy), Complex.ofReal_one]
  · have hu : tsupport z ⊆ tsupport b := by
      apply closure_mono
      intro y hy
      change (b y : ℂ) ≠ 0 at hy
      change b y ≠ 0
      exact fun h => hy (by rw [h,Complex.ofReal_zero])
    rw [b.tsupport_eq] at hu
    refine hu.trans (Subset.trans ?_ hsub)
    intro y hy
    change dist y x ≤ r/2 at hy
    exact mem_ball.mpr (by linarith)

/-- The number of pieces, their scales and their smooth cutoffs are
chosen before the plateau multiplier ℓ and independently of h. -/
theorem annulus_partition (φ : Plane → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (h0 : (0 : Plane) ∉ tsupport φ) :
    ∃ (q : ℕ) (σ : Fin q → ℝ) (ψ : Fin q → Plane → ℂ),
      (∀ j, 0 < σ j) ∧
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ tsupport φ ∩ openShell (σ j)) ∧
      ∀ ℓ : Plane → ℂ, (∀ ξ, ‖ξ‖ ∈ Icc (1:ℝ) 2 → ℓ ξ = 1) →
        ∀ ξ, φ ξ = ∑ j, ψ j ξ * ℓ (σ j • ξ) := by
  classical
  have hn (x : tsupport φ) : x.val ≠ 0 := by
    intro h
    exact h0 (h ▸ x.property)
  choose σ U b hs ho hm hb hone hsub using fun x => shell_bump (hn x)
  have cov : tsupport φ ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩
  obtain ⟨s,hs'⟩ := (show IsCompact (tsupport φ) from hk).elim_finite_subcover U ho cov
  let q := Fintype.card ↥s
  let e : Fin q ≃ ↥s := (Fintype.equivFin ↥s).symm
  let p : Fin q → tsupport φ := fun j => (e j).val
  have hc (x : Plane) (hx : x ∈ tsupport φ) :
      ∃ j ∈ (Finset.univ : Finset (Fin q)), x ∈ U (p j) := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hs' hx)
    obtain ⟨hys,hxy⟩ := mem_iUnion.mp hy
    refine ⟨e.symm ⟨y,hys⟩,Finset.mem_univ _,?_⟩
    simpa only [p,Equiv.apply_symm_apply] using hxy
  obtain ⟨ψ,hψ,split⟩ := allocate (fun j => U (p j)) (fun j => b (p j))
    (fun j => ho (p j)) (fun j => hb (p j)) (fun j => hone (p j))
    Finset.univ φ hφ hc
  have hsupp (j : Fin q) : tsupport (ψ j) ⊆ tsupport φ ∩ openShell (σ (p j)) := by
    intro x hx
    obtain ⟨hu,hv⟩ := (hψ j (Finset.mem_univ _)).2 hx
    exact ⟨hu,hsub _ hv⟩
  refine ⟨q,fun j => σ (p j),ψ,fun j => hs _,?_,?_⟩
  · intro j
    refine ⟨(hψ j (Finset.mem_univ _)).1,?_,hsupp j⟩
    exact (show IsCompact (tsupport φ) from hk).of_isClosed_subset
      isClosed_closure (fun x hx => (hsupp j hx).1)
  · intro ℓ hℓ ξ
    refine (split ξ).trans (Finset.sum_congr rfl ?_)
    intro j _
    by_cases hz : ψ j ξ = 0
    · rw [hz,zero_mul]
    have h := (hsupp j (subset_closure hz)).2
    rw [hℓ _ ⟨h.1.le,h.2.le⟩,mul_one]

#print axioms support_product
#print axioms support_residual
#print axioms allocate
#print axioms shell_bump
#print axioms annulus_partition

end Helmholtz.Nontrapping.EscapeGraph
end
