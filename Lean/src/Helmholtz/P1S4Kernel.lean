import Helmholtz.P1S4Sandwich

/-! Lemma 4.2 lines 895–898, C. Passage from a rapid localized L²
operator estimate to PropagationBounds. The inputs are a twice
regularized factorization and derivative estimates on the smoothed
delta rows. The rate for the separated kernel is not an input. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.P1S4Sandwich
open scoped Topology ContDiff
namespace Helmholtz.P1S4Kernel

structure Regular (W : Pair → ℂ) (A : Op) (j : ℕ) where
  J : Op
  C : Op
  row : Pair → Row
  column : Pair → State
  rowSmooth : ContDiff ℝ j row
  colSmooth : ContDiff ℝ j column
  operators : A = outer J C
  kernels : W = fun x => row x (middle J C (column x))

theorem smooth {W : Pair → ℂ} {A : Op} (h : ∀ j, Nonempty (Regular W A j)) :
    ContDiff ℝ ∞ W := by
  apply contDiff_infty.mpr
  intro j
  obtain ⟨R⟩ := h j
  rw [R.kernels]
  exact R.rowSmooth.clm_apply (((middle R.J R.C).restrictScalars ℝ).contDiff.comp R.colSmooth)

structure Bounds {W : Pair → ℂ} {A : Op} {j : ℕ} (R : Regular W A j)
    (S : Set Pair) (D h : ℝ) (p : ℕ) : Prop where
  contraction : ‖R.J‖ ≤ 1
  high : ‖R.C‖ ≤ D
  rows : ∀ x ∈ S, ∀ i ≤ j, ‖iteratedFDeriv ℝ i R.row x‖ ≤ D / h^p
  columns : ∀ x ∈ S, ∀ i ≤ j, ‖iteratedFDeriv ℝ i R.column x‖ ≤ D / h^p

theorem point {W : Pair → ℂ} {A : Op} {j : ℕ} (R : Regular W A j)
    {S : Set Pair} {D h : ℝ} {p : ℕ} (hd : 0 < D) (hh : 0 < h)
    (hr : Bounds R S D h p) (N : ℕ) {L : ℝ} (hl : 0 < L)
    (ha : ‖A‖ ≤ L*h^(4*(N+2*p))) (x : Pair) (hx : x ∈ S) :
    ‖iteratedFDeriv ℝ j W x‖ ≤ ((D+L) * comb j * D^2) * h^N := by
  have h1 : ‖R.C‖ ≤ D+L := hr.high.trans (le_add_of_nonneg_right hl.le)
  have h2 : ‖outer R.J R.C‖ ≤ (D+L)*h^(4*(N+2*p)) := by
    rw [← R.operators]
    exact ha.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd.le) (by positivity))
  have hn := gain _ _ hr.contraction (by positivity) hh _ h1 h2
  rw [R.kernels]
  refine (derivative R.row R.column (middle R.J R.C) j x (D:=D/h^p)
    (by positivity) R.rowSmooth R.colSmooth (hr.rows x hx) (hr.columns x hx)).trans ?_
  have hc : 0 ≤ comb j := by unfold comb; positivity
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ comb j * (D/h^p)^2)).trans_eq ?_
  rw [pow_add,mul_comm 2 p,pow_mul]
  field_simp

def Rapid (A : ℝ → ℝ → Op) (sep : ℝ → ℝ → Prop) (T : ℝ) : Prop :=
  ∀ N : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ t, |t| ≤ T → sep h t → ‖A h t‖ ≤ L*h^N

theorem transfer (U W : ℝ → ℝ → Pair → ℂ) (A : ℝ → ℝ → Op)
    (sep : ℝ → ℝ → Prop) (S : Set Pair) (T : ℝ) (hA : Rapid A sep T)
    (hun : ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ (r : Data.Plane → Row)
      (u : Data.Plane → State), (∀ x, ‖r x‖ ≤ D/h) ∧ (∀ y, ‖u y‖ ≤ D/h) ∧
      ∀ t, |t| ≤ T → ∃ V : Op, ‖V‖ ≤ 1 ∧ ∀ x : Pair, U h t x = r x.1 (V (u x.2)))
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → sep h t →
      ∀ j, Nonempty (Regular (W h t) (A h t) j))
    (hb : ∀ j : ℕ, ∃ (D : ℝ) (p : ℕ), 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ t, |t| ≤ T → sep h t → ∃ R : Regular (W h t) (A h t) j, Bounds R S D h p) :
    PropagationBounds U W sep S T := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hs] with h hr
    intro t ht hsep x _
    exact (smooth (hr t ht hsep)).contDiffAt
  · obtain ⟨D,hD,hu⟩ := hun
    refine ⟨D^2,by positivity,?_⟩
    filter_upwards [hu] with h hr
    obtain ⟨r,u,h1,h2,hV⟩ := hr
    intro t ht x
    obtain ⟨V,hv,he⟩ := hV t ht
    rw [he,← div_pow,sq]
    have h₂ := (V.le_opNorm (u x.2)).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (h2 _))
    exact ((r x.1).le_opNorm _).trans
      (mul_le_mul (h1 x.1) h₂ (norm_nonneg _) ((norm_nonneg _).trans (h1 x.1)))
  · intro j N
    obtain ⟨D,p,hD,hr⟩ := hb j
    obtain ⟨L,hL,hl⟩ := hA (4*(N+2*p))
    have hc : 0 ≤ comb j := by unfold comb; positivity
    refine ⟨1+(D+L)*comb j*D^2,by positivity,?_⟩
    filter_upwards [hr,hl,self_mem_nhdsWithin] with h hr' hl' hh
    intro t ht hsep x hx
    obtain ⟨R,hR⟩ := hr' t ht hsep
    exact (point R hD hh hR N hL (hl' t ht hsep) x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le)
        (pow_nonneg (le_of_lt hh) _))

#print axioms smooth
#print axioms point
#print axioms transfer
end Helmholtz.P1S4Kernel
end
