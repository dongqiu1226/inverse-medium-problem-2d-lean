import Mathlib

/-!
Locality for distribution kernels in Lemma 4.9 (lines 1253–1271).
The definition of dsupport is an intersection of closed sets. To pass from
membership in its complement to vanishing on a compact test we use finitely
many smooth cutoffs. This proof also applies to the product with the max norm.
-/

noncomputable section
namespace Helmholtz.KernelLocality

open Set TopologicalSpace Metric Distribution
open scoped Distributions ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Test (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : Opens E), ℝ)

abbrev Kernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓'((⊤ : Opens E), ℂ)

/-- A smooth factor need not be compactly supported if the test already is. -/
def cut (u : Test E) (g : E → ℝ) (hg : ContDiff ℝ ∞ g) : Test E :=
  ⟨fun x => u x * g x, u.contDiff.mul hg,
    u.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mul_subset_left (f := (u : E → ℝ)) (g := g)),
    fun _ _ => Set.mem_univ _⟩

-- Paper Lemma 4.9, lines 1253–1271. Classification C (proof for this application).
theorem cut_left (u : Test E) (g : E → ℝ) (hg : ContDiff ℝ ∞ g) :
    tsupport (cut u g hg) ⊆ tsupport u :=
  tsupport_mul_subset_left (f := (u : E → ℝ)) (g := g)

-- Paper Lemma 4.9, lines 1253–1271. Classification C (proof for this application).
theorem cut_right (u : Test E) (g : E → ℝ) (hg : ContDiff ℝ ∞ g) :
    tsupport (cut u g hg) ⊆ tsupport g :=
  tsupport_mul_subset_right (f := (u : E → ℝ)) (g := g)

/-- Each cutoff removes an open piece from the remaining test. -/
-- Paper Lemma 4.9, lines 1253–1271. Classification C (proof for this application).
theorem finite_locality {ι : Type*} (K : Kernel E) (U : ι → Set E)
    (ho : ∀ i, IsOpen (U i)) (g : ι → E → ℝ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (one : ∀ i, ∀ x ∈ U i, g i x = 1)
    (hz : ∀ i, IsVanishingOn K (tsupport (g i))) (s : Finset ι) :
    ∀ u : Test E, tsupport u ⊆ ⋃ i ∈ s, U i → K u = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    have h : u = 0 := by
      apply TestFunction.ext
      intro x
      change u x = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      simpa using hu hx
    rw [h, map_zero]
  | @insert i s hi ih =>
    intro u hu
    let a := cut u (g i) (hg i)
    let b := cut u (fun x => 1 - g i x) (contDiff_const.sub (hg i))
    have ha : K a = 0 := hz i a (cut_right _ _ _)
    have hb : K b = 0 := by
      apply ih
      intro x hx
      have hxu : x ∈ tsupport u := cut_left _ _ _ hx
      have hnot : x ∉ U i := by
        intro hxi
        have hs : tsupport b ⊆ (U i)ᶜ := by
          apply closure_minimal _ (ho i).isClosed_compl
          intro y hy hyi
          change u y * (1 - g i y) ≠ 0 at hy
          exact hy (by rw [one i y hyi, sub_self, mul_zero])
        exact hs hx hxi
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hu hxu)
      obtain ⟨hj', hmem⟩ := mem_iUnion.mp hj
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · exact (hnot hmem).elim
      · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj', hmem⟩⟩
    have hsplit : u = a + b := by
      apply TestFunction.ext
      intro x
      change u x = u x * g i x + u x * (1 - g i x)
      ring
    rw [hsplit, map_add, ha, hb, add_zero]

/-- Test functions with support disjoint from the distributional support
are annihilated. Only finitely many local vanishing statements are used. -/
-- Paper Lemma 4.9, lines 1253–1271. Classification C (proof for this application).
theorem outside_support (K : Kernel E) (u : Test E)
    (h : ∀ x ∈ tsupport u, x ∉ dsupport K) : K u = 0 := by
  classical
  let I := ↥(tsupport u)
  have local_cut (i : I) : ∃ b : ContDiffBump (i : E), IsVanishingOn K (tsupport b) := by
    obtain ⟨V, hv, ho, hi⟩ := (notMem_dsupport_iff (i : E)).mp (h i i.property)
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hi)
    let b : ContDiffBump (i : E) := ⟨r/3, r/2, by linarith, by linarith⟩
    refine ⟨b, IsVanishingOn.mono ?_ hv⟩
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show b.rOut < r by
      change r/2 < r
      linarith)).trans hs
  choose b hb using local_cut
  let U : I → Set E := fun i => ball i.val (b i).rIn
  have cover : tsupport u ⊆ ⋃ i, U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (b ⟨x,hx⟩).rIn_pos⟩
  obtain ⟨s, hs⟩ := u.hasCompactSupport.isCompact.elim_finite_subcover U
    (fun _ => isOpen_ball) cover
  exact finite_locality K U (fun _ => isOpen_ball) (fun i => ⇑(b i))
    (fun i => (b i).contDiff)
    (fun i _ hx => (b i).one_of_mem_closedBall (ball_subset_closedBall hx))
    hb s u hs

/-- Test a kernel on an elementary real tensor. -/
-- Paper Lemma 4.9, lines 1253–1271. Classification C (proof for this application).
theorem tensor_tsupport (φ ψ : E → ℝ) :
    tsupport (fun p : E × E => φ p.1 * ψ p.2) ⊆ tsupport φ ×ˢ tsupport ψ := by
  apply closure_minimal _ ((isClosed_tsupport φ).prod (isClosed_tsupport ψ))
  intro p hp
  change φ p.1 * ψ p.2 ≠ 0 at hp
  exact ⟨subset_tsupport φ (left_ne_zero_of_mul hp),
    subset_tsupport ψ (right_ne_zero_of_mul hp)⟩

def tensor (φ ψ : E → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hd' : ContDiff ℝ ∞ ψ) (hc' : HasCompactSupport ψ) : Test (E × E) :=
  ⟨fun p => φ p.1 * ψ p.2, (hd.comp contDiff_fst).mul (hd'.comp contDiff_snd),
    (hc.isCompact.prod hc'.isCompact).of_isClosed_subset
      (isClosed_tsupport _) (tensor_tsupport φ ψ), fun _ _ => Set.mem_univ _⟩

#print axioms cut_left
#print axioms cut_right
#print axioms finite_locality
#print axioms outside_support
#print axioms tensor_tsupport

end Helmholtz.KernelLocality
end
