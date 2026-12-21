import ScRightBoxes
import EscapeRectangles

/-!
Lemma 4.8, lines 1210–1211 and 1231–1236. This real
variant of the finite partition preserves 0≤a≤1 and hence
gives a nonnegative physical symbol in every member.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial
open Metric

theorem positive_support (f g : Plane → ℝ) :
    tsupport (fun x ↦ f x * g x) ⊆ tsupport f ∩ tsupport g := by
  refine closure_minimal ?_ (isClosed_closure.inter isClosed_closure)
  intro x hx
  change f x * g x ≠ 0 at hx
  exact ⟨subset_closure (left_ne_zero_of_mul hx), subset_closure (right_ne_zero_of_mul hx)⟩

theorem remainder_support {f g : Plane → ℝ} {U : Set Plane}
    (ho : IsOpen U) (hone : ∀ x ∈ U, g x = 1) :
    tsupport (fun x ↦ f x * (1-g x)) ⊆ tsupport f \ U := by
  refine closure_minimal ?_ (isClosed_closure.inter ho.isClosed_compl)
  intro x hx
  change f x * (1-g x) ≠ 0 at hx
  refine ⟨subset_closure (left_ne_zero_of_mul hx),?_⟩
  intro h
  exact hx (by simp [hone x h])

/-- Assign one smooth piece at a time, multiplying the residual by
1-b at each step. The support of each piece stays inside the original
support, including at every boundary of the cover. -/
theorem allocate_real {ι : Type*}
    (U : ι → Set Plane) (b : ι → Plane → ℝ)
    (ho : ∀ i, IsOpen (U i))
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hrange : ∀ i x, b i x ∈ Icc (0:ℝ) 1) (hone : ∀ i x, x ∈ U i → b i x = 1)
    (s : Finset ι) (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφr : ∀ x, φ x ∈ Icc (0:ℝ) 1)
    (cov : ∀ x ∈ tsupport φ, ∃ j ∈ s, x ∈ U j) :
    ∃ ψ : ι → Plane → ℝ,
      (∀ j ∈ s, ContDiff ℝ ∞ (ψ j) ∧ tsupport (ψ j) ⊆ tsupport φ ∩ tsupport (b j)
        ∧ ∀ x, ψ j x ∈ Icc (0:ℝ) 1) ∧
        ∀ x, φ x = ∑ j ∈ s, ψ j x := by
  classical
  induction s using Finset.induction_on generalizing φ with
  | empty =>
    refine ⟨fun _ _ ↦ 0,by simp,?_⟩
    intro x
    rw [Finset.sum_empty]
    by_contra h
    obtain ⟨j,hj,_⟩ := cov x (subset_closure h)
    exact Finset.notMem_empty j hj
  | @insert i s hi ih =>
    let r := fun x ↦ φ x * (1-b i x)
    have hr : ContDiff ℝ ∞ r := hφ.mul (contDiff_const.sub (hb i))
    have hs : tsupport r ⊆ tsupport φ \ U i := remainder_support (ho i) (hone i)
    have hcov (x : Plane) (hx : x ∈ tsupport r) : ∃ j ∈ s, x ∈ U j := by
      obtain ⟨j,hj,hu⟩ := cov x (hs hx).1
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact ((hs hx).2 hu).elim
      · exact ⟨j,h,hu⟩
    have hr' (x : Plane) : r x ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (hφr _).1 (sub_nonneg.mpr (hrange i _).2),
        (mul_le_of_le_one_right (hφr _).1 (sub_le_self _ (hrange i _).1)).trans
          (hφr _).2⟩
    obtain ⟨ψ,hψ,hsum⟩ := ih r hr hr' hcov
    let z := fun j ↦ if j = i then (fun x ↦ φ x * b i x) else ψ j
    have hstay (j : ι) (hj : j ∈ s) : z j = ψ j :=
      if_neg (fun h : j = i ↦ hi (h ▸ hj))
    refine ⟨z,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        rw [show z i = fun x ↦ φ x * b i x by simp [z]]
        exact ⟨hφ.mul (hb i),positive_support _ _,fun x ↦
          ⟨mul_nonneg (hφr x).1 (hrange i x).1,
            (mul_le_of_le_one_right (hφr x).1 (hrange i x).2).trans (hφr x).2⟩⟩
      · rw [hstay j h]
        refine ⟨(hψ j h).1,?_,(hψ j h).2.2⟩
        intro x hx
        obtain ⟨hx₁,hx₂⟩ := (hψ j h).2.1 hx
        exact ⟨(hs hx₁).1,hx₂⟩
    · intro x
      have he : (∑ j ∈ s, z j x) = ∑ j ∈ s, ψ j x :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hstay j hj]
      rw [Finset.sum_insert hi,he,← hsum]
      simp only [z,if_true,r]
      ring



theorem partition_real {r : ℝ} (hr : 0 < r) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hf' : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    ∃ (n : ℕ) (z : Fin n → Plane) (a : Fin n → Plane → ℝ), (∀ x, f x = ∑ j, a j x) ∧
      (∀ j, ContDiff ℝ ∞ (a j) ∧ HasCompactSupport (a j) ∧
        tsupport (a j) ⊆ tsupport f ∧ ∀ x, a j x ∈ Icc (0:ℝ) 1) ∧
      ∀ j, z j ∈ tsupport f ∧ ∀ x ∈ tsupport (a j), ‖z j - x‖ ≤ r := by
  classical
  let U := fun x : tsupport f ↦ ball x.val (r/2)
  have hcov : tsupport f ⊆ ⋃ x, U x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos hr)⟩
  have hc : IsCompact (tsupport f) := hk
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ ↦ isOpen_ball) hcov
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  let z := fun j ↦ ((e j).val).val
  let b (j : Fin n) : ContDiffBump (z j) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let p := fun j : Fin n ↦ fun x : Plane ↦ (b j x : ℝ)
  let A := fun j ↦ ball (z j) (r/2)
  have hp (j : Fin n) : ContDiff ℝ ∞ (p j) :=
    (b j).contDiff
  have hone (j : Fin n) (x : Plane) (hx : x ∈ A j) : p j x = 1 := by
    unfold p
    exact (b j).one_of_mem_closedBall (ball_subset_closedBall hx)
  have cover (x : Plane) (hx : x ∈ tsupport f) :
      ∃ j ∈ (Finset.univ : Finset (Fin n)), x ∈ A j := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hys,hxy⟩ := mem_iUnion.mp hy
    refine ⟨e.symm ⟨y,hys⟩,Finset.mem_univ _,?_⟩
    simpa only [A,z,U,Equiv.apply_symm_apply] using hxy
  obtain ⟨a,ha,hsum⟩ := allocate_real A p (fun _ ↦ isOpen_ball) hp
    (fun j x ↦ ⟨(b j).nonneg,(b j).le_one⟩) hone Finset.univ f hf hf' cover
  have hsub (j : Fin n) : tsupport (a j) ⊆ tsupport f :=
    fun _ hx ↦ ((ha j (Finset.mem_univ j)).2.1 hx).1
  refine ⟨n,z,a,hsum,?_,?_⟩
  · intro j
    exact ⟨(ha j (Finset.mem_univ j)).1,hc.of_isClosed_subset
      isClosed_closure (hsub j),hsub j,(ha j (Finset.mem_univ j)).2.2⟩
  · intro j
    refine ⟨(e j).val.property,?_⟩
    intro x hx
    have hsub' : tsupport (p j) ⊆ tsupport (b j) := Subset.rfl
    have hb := hsub' ((ha j (Finset.mem_univ j)).2.1 hx).2
    rw [(b j).tsupport_eq,Metric.mem_closedBall,dist_comm,dist_eq_norm_sub] at hb
    exact hb

#print axioms positive_support
#print axioms remainder_support
#print axioms allocate_real
#print axioms partition_real

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
