import NextB3Drift

/-! main.tex, Lemma 5.2, differentiated large-argument expansion.
The only special-function input below is the fixed-order, positive-axis
scalar Hankel expansion after removal of the outgoing exponential. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift (wave)
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1700000

def raw (H : Profile) (ν : ℕ) (t : ℝ) := wave (π/4-t) * H ν t

/-- DLMF §10.17, fixed orders 0 and 1. The positive-axis expansion
(10.17.5) is differentiated after stripping off the exponential, through
order three. A single threshold suffices for the finite set of orders. -/
def HankelSymbol (H : Profile) : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ ν : ℕ, ν ≤ 1 → ∀ j : ℕ, j ≤ 3 →
    ∀ t : ℝ, T ≤ t → ContDiffAt ℝ 1 (iteratedDeriv j (raw H ν)) t ∧
      ‖iteratedDeriv j (raw H ν) t‖ ≤ C/(Real.sqrt t*t^j)

def column (H : Profile) (ν : ℕ) (k : ℝ) (j : ℕ) (r : ℝ) :=
  ((Real.sqrt k*k^j:ℝ):ℂ) * iteratedDeriv j (raw H ν) (k*r)

variable {H : Profile} {ν j n : ℕ} {C T k r d R A B : ℝ} {x z : Plane} {S : Set Plane}

theorem column_diff
    (h : ContDiffAt ℝ 1 (iteratedDeriv j (raw H ν)) (k*r)) :
    ContDiffAt ℝ 1 (column H ν k j) r ∧
    HasDerivAt (column H ν k j) (column H ν k (j+1) r) r := by
  refine ⟨contDiffAt_const.mul (h.comp r (contDiffAt_const.mul contDiffAt_id)),?_⟩
  have hd := ((h.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).const_mul k)).const_mul ((Real.sqrt k*k^j:ℝ):ℂ)
  have he : column H ν k (j+1) r = ((Real.sqrt k*k^j:ℝ):ℂ) *
      (k • deriv (iteratedDeriv j (raw H ν)) (k*r)) := by
    rw [column,pow_succ,iteratedDeriv_succ,Complex.real_smul]
    push_cast
    ring
  rw [he]
  simpa only [column,Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,mul_one] using! hd

theorem column_size (hk : 0 < k) (hc : 0 < C) (hR : 0 < R) (hR' : R ≤ 1)
    (hr : R ≤ r) (hj : j ≤ 3)
    (hh : ‖iteratedDeriv j (raw H ν) (k*r)‖ ≤ C/(Real.sqrt (k*r)*(k*r)^j)) :
    ‖column H ν k j r‖ ≤ C/(Real.sqrt R*R^3) := by
  have hr' := hR.trans_le hr
  rw [column,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [Real.sqrt_mul hk.le,mul_pow]
  calc
    _ = C/(Real.sqrt r*r^j) := by
      have hs := Real.sqrt_pos.mpr hk
      field_simp <;> ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hc.le (by positivity)
      exact mul_le_mul (Real.sqrt_le_sqrt hr)
        ((pow_le_pow_of_le_one hR.le hR' hj).trans (pow_le_pow_left₀ hR.le hr _))
        (by positivity) (Real.sqrt_nonneg _)

def columnCost (A B : ℝ) : ℕ → ℝ
  | 0 => B
  | n+1 => max B ((2:ℝ)^n*A*columnCost A B n)

theorem column_nonneg (A : ℝ) (hB : 0 ≤ B) (n : ℕ) : 0 ≤ columnCost A B n := by
  cases n with
  | zero => exact hB
  | succ n => exact hB.trans (le_max_left _ _)

theorem compose_rect {f : ScalarField} (ho : IsOpen S)
    (hf : Rect S n A f) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (g : ℕ → ℝ → ℂ)
    (h : ∀ j ≤ n, ∀ x ∈ S, ‖g j (f x)‖ ≤ B ∧ ContDiffAt ℝ 1 (g j) (f x) ∧
      HasDerivAt (g j) (g (j+1) (f x)) (f x)) :
    Rect S n (columnCost A B n) (g 0 ∘ f) := by
  induction n generalizing g with
  | zero => exact fun x hx => (h 0 le_rfl x hx).1
  | succ n ih =>
    refine ⟨fun x hx => ⟨(h 0 (by omega) x hx).1.trans (le_max_left _ _),
      (h 0 (by omega) x hx).2.1.comp x (hf.smooth hx)⟩,?_⟩
    have hv := ih hf.down (fun j => g (j+1))
      (fun j hj => h (j+1) (by omega))
    intro i
    have hh := ((hf.next i).complex ho).times ho hA (column_nonneg A hB n) hv
    apply (hh.enlarge (le_max_right _ _)).congr ho
    intro z hz
    have hd := (h 0 (by omega) z hz).2.2.hasFDerivAt.comp z (hf.diff hz).hasFDerivAt
    change ((part i f z : ℝ) : ℂ) * g 1 (f z) = fderiv ℝ (g 0 ∘ f) z (basisVec i)
    simp only [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply,Complex.real_smul,part,dirOne]

theorem symbol_rect (h : HankelSymbol H) (hd : 0 < d) (hA : 0 ≤ A) :
    ∃ K B : ℝ, 1 ≤ K ∧ 0 ≤ B ∧ ∀ k, K ≤ k → ∀ ν : ℕ, ν ≤ 1 →
      ∀ S : Set Plane, IsOpen S → ∀ f : ScalarField, Rect S 3 A f →
        (∀ z ∈ S, d ≤ f z) → Rect S 3 B (column H ν k 0 ∘ f) := by
  obtain ⟨C,T,hc,ht,hg⟩ := h
  let R := min d 1
  have hr : 0 < R := lt_min hd zero_lt_one
  let B := C/(Real.sqrt R*R^3)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨max 1 (T/d),columnCost A B 3,le_max_left _ _,column_nonneg A hB _,?_⟩
  intro k hk ν hν S ho f hf hf'
  have hk' := zero_lt_one.trans_le ((le_max_left _ _).trans hk)
  apply compose_rect ho hf hA hB (column H ν k)
  intro j hj z hz
  have hv := hf' z hz
  have hh := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hk)
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left hv hk'.le)
  obtain ⟨h₀,h₂⟩ := hg ν hν j hj (k*f z) h₁
  exact ⟨column_size hk' hc hr (min_le_right _ _) ((min_le_left _ _).trans hv) hj h₂,
    column_diff h₀⟩

#print axioms column_diff
#print axioms symbol_rect
end Helmholtz.Simple.Upper.Defect.Shell
end
