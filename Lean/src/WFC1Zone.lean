import WFC3Copies
import WFC1Physical

/-! Realize both directions of the uniform ordered reduction on the
actual signed strip sequence. The labels extend by zero to all natural
numbers, as required by the global order in ordered_hs. -/
noncomputable section
open Set Helmholtz.Data
open scoped ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Model Helmholtz.Instability.Strip

variable (R : ℕ) (W : ℝ) (E : Plane ≃ₗᵢ[ℝ] ℂ)
def signedPatch (i : ℕ) (z : ℂ) : ℝ :=
  if i < 2^R then (Patch.sgn R i : ℝ) * lensPatch R W i (E.symm z) else 0

theorem smooth_patch (i : ℕ) : ContDiff ℝ ∞ (signedPatch R W E i) := by
  unfold signedPatch
  by_cases h : i < 2^R
  · simp only [if_pos h]
    refine ContDiff.comp (g:=fun p : Plane => (Patch.sgn R i : ℝ) * lensPatch R W i p)
      ?_ E.symm.toContinuousLinearEquiv.contDiff
    have h₀ : ContDiff ℝ ∞ (fun z : Plane => z 0) :=
      (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff
    have h₁ : ContDiff ℝ ∞ (fun z : Plane => z 1) :=
      (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff
    have hx : ContDiff ℝ ∞ (fun z : Plane => (z 0 - i * spacing R) / radius R W) :=
      (h₀.sub contDiff_const).div_const _
    have hy : ContDiff ℝ ∞ (fun z : Plane => ((-1:ℝ)^i * z 1 - W/8) / radius R W) :=
      ((contDiff_const.mul h₁).sub contDiff_const).div_const _
    exact contDiff_const.mul ((windowBump.contDiff.comp hx).mul (windowBump.contDiff.comp hy))
  · simp only [if_neg h]
    exact contDiff_const

theorem one_piece (hw : 0 < W) (i : ℕ) {z : ℂ} (hz : signedPatch R W E i z ≠ 0) :
    signedCopies R W (E.symm z) = signedPatch R W E i z := by
  by_cases hi : i < 2^R
  · rw [signedPatch,if_pos hi] at hz ⊢
    unfold signedCopies
    refine Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) ?_
    intro j _ hji
    have h : lensPatch R W j (E.symm z) = 0 := by
      rcases lt_or_gt_of_ne hji with h|h
      · by_contra hj
        exact right_ne_zero_of_mul hz (patches_disjoint hw h hj)
      · exact patches_disjoint hw h (right_ne_zero_of_mul hz)
    rw [h,mul_zero]
  · simp [signedPatch,hi] at hz

variable (M : Model ℂ) (hw : 0 < W) (hc : M.χ = signedCopies R W ∘ E.symm)
include hw hc in
theorem piece_support (i : ℕ) : tsupport (signedPatch R W E i) ⊆ tsupport M.χ := by
  apply closure_mono
  intro z hz
  change M.χ z ≠ 0
  rw [hc,Function.comp_apply,one_piece R W E hw i hz]
  exact hz

def pieces (hw : 0 < W) (hc : M.χ = signedCopies R W ∘ E.symm) (i : ℕ) : Model ℂ where
  r := M.r
  χ := signedPatch R W E i
  ℓ := M.ℓ
  norm := M.norm
  sr := M.sr
  cr := M.cr
  sc := smooth_patch R W E i
  cc := M.cc.of_isClosed_subset (isClosed_tsupport _) (piece_support R W E M hw hc i)

theorem pieces_sum (N : ℝ) (z : ℂ) :
    M.Q N z = ∑ i ∈ Finset.range (2^R), (pieces R W E M hw hc i).Q N z := by
  change M.χ z * Real.cos (N*M.ℓ z) = ∑ i ∈ Finset.range (2^R),
    signedPatch R W E i z * Real.cos (N*M.ℓ z)
  rw [hc,Function.comp_apply,signedCopies,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [signedPatch,if_pos (Finset.mem_range.mp hi)]
  rfl

variable {e d : ℂ} {a b w c : ℝ}
theorem pieces_inside (hb : M.Background) (hs : M.Channel e d a b w c) (i : ℕ) :
    PatchInside e d a b w (pieces R W E M hw hc i) := by
  intro z hz
  have h := piece_support R W E M hw hc i hz
  exact ⟨(hb.inside z h).1,hs.patches z h⟩

theorem piece_bounds (he : ∀ z, inner ℝ e z = E.symm z 0) (i : ℕ)
    {z : ℂ} (hz : z ∈ tsupport (pieces R W E M hw hc i).χ) :
    |inner ℝ e z - i * spacing R| ≤ spacing R / 64 := by
  have hcl : IsClosed {z : ℂ | |inner ℝ e z - i * spacing R| ≤ spacing R / 64} :=
    isClosed_le (by fun_prop) continuous_const
  refine closure_minimal (s:=Function.support (signedPatch R W E i)) ?_ hcl hz
  intro x hx
  change signedPatch R W E i x ≠ 0 at hx
  change |inner ℝ e x - i * spacing R| ≤ spacing R / 64
  rw [he]
  unfold signedPatch at hx
  split at hx
  · exact (patch_bounds hw (right_ne_zero_of_mul hx)).1
  · exact (hx rfl).elim

theorem pieces_order (he : ∀ z, inner ℝ e z = E.symm z 0) (i j : ℕ) (hij : j < i) :
    ReversedPair e 1 (pieces R W E M hw hc i) (pieces R W E M hw hc j) ∧
    ReversedPair e (-1) (pieces R W E M hw hc j) (pieces R W E M hw hc i) := by
  have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast hij
  have hl := mul_le_mul_of_nonneg_right hh (spacing_pos R).le
  let m := ((j:ℝ)+1/2) * spacing R
  have h₁ (z) (hz : z ∈ tsupport (pieces R W E M hw hc i).χ) : m < inner ℝ e z := by
    unfold m
    linarith [(abs_le.mp (piece_bounds R W E M hw hc he i hz)).1,spacing_pos R]
  have h₂ (z) (hz : z ∈ tsupport (pieces R W E M hw hc j).χ) : inner ℝ e z < m := by
    unfold m
    linarith [(abs_le.mp (piece_bounds R W E M hw hc he j hz)).2,spacing_pos R]
  refine ⟨⟨m,fun z hz => ?_,fun z hz => ?_⟩,⟨-m,fun z hz => ?_,fun z hz => ?_⟩⟩
  · simpa using (h₁ z hz).le
  · simpa using h₂ z hz
  · simpa using (neg_le_neg (h₂ z hz).le)
  · simpa using neg_lt_neg (h₁ z hz)

#print axioms smooth_patch
#print axioms one_piece
#print axioms piece_support
#print axioms pieces_sum
#print axioms pieces_inside
#print axioms piece_bounds
#print axioms pieces_order
end Helmholtz.Instability.P1HS.Cone.WFC1

