import GePullback
import GeTransport

/-!
Appendix B.2, lines 2952–2987. Classification C.
Evaluate the actual finite polynomial along a real moving ray before
pulling back the angular jet. The outer powers of u account for
the coefficients of the medium and phase polynomials.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Rows := ℕ → Two

def polynomialAt (J : ℕ) (F : Rows) : Two :=
  fun u z => ∑ i ∈ Finset.range (J+1), (u:ℂ)^i * F i u z

def regularRows (J : ℕ) (θ : ℝ) (F : Rows) := ∀ i ≤ J, smoothTwo J θ (F i)

def series (J : ℕ) (p : P) (θ : ℝ) (F : Rows) :=
  tower J X (fun i => pull J p θ (F i))

def cauchy (F G : Rows) : Rows :=
  fun i u z => ∑ j ∈ Finset.range (i+1), F j u z * G (i-j) u z

variable {J : ℕ} {θ : ℝ} {p : P} {F G H : Rows}

theorem regularRows.polynomial (h : regularRows J θ F) :
    smoothTwo J θ (polynomialAt J F) := by
  refine smoothTwo_sum _ (F := fun i u z => (u:ℂ)^i * F i u z) ?_
  intro i hi
  exact (param_pow J θ i).mul (h i (by simpa using hi))

theorem regularRows.cauchy (hf : regularRows J θ F) (hg : regularRows J θ G) :
    regularRows J θ (Ge.cauchy F G) := by
  intro i hi
  refine smoothTwo_sum _ (F := fun j u z => F j u z * G (i-j) u z) ?_
  intro j hj
  have h := Finset.mem_range.mp hj
  exact (hf j (by omega)).mul (hg (i-j) (by omega))

theorem regularRows.add (hf : regularRows J θ F) (hg : regularRows J θ G) :
    regularRows J θ (fun i u z => F i u z + G i u z) :=
  fun i hi => (hf i hi).add (hg i hi)

theorem series_eval (hp : Vanish 1 p) (hf : regularRows J θ F) :
    Match J (pull J p θ (polynomialAt J F)) (series J p θ F) := by
  let B := fun (i : ℕ) (u z : ℝ) => (u:ℂ)^i * F i u z
  have hB : ∀ i ∈ Finset.range (J+1), smoothTwo J θ (B i) :=
    fun i hi => (param_pow J θ i).mul (hf i (by simpa using hi))
  change Match J (pull J p θ (fun u z => ∑ i ∈ Finset.range (J+1), B i u z)) _
  rw [pull_sum p _ hB]
  unfold series tower
  refine match_sum _ _ _ ?_
  intro i hi
  exact (pull_mul hp (param_pow J θ i) (hf i (by simpa using hi))).trans
    ((pull_param_pow J hp θ i).mul (Match.refl _ _))

theorem series_congr (p : P)
    (he : ∀ i ≤ J, ∀ᶠ u in 𝓝 (0:ℝ), F i u =ᶠ[𝓝 θ] G i u) :
    series J p θ F = series J p θ G := by
  unfold series tower
  refine Finset.sum_congr rfl ?_
  intro i hi
  dsimp only
  rw [pull_congr J p (he i (by simpa using hi))]

theorem series_zero (J : ℕ) (p : P) (θ : ℝ) :
    series J p θ (fun _ _ _ => 0) = 0 := by
  simp [series,tower,pull_zero]

theorem series_add (p : P) (hf : regularRows J θ F) (hg : regularRows J θ G) :
    series J p θ (fun i u z => F i u z + G i u z) =
      series J p θ F + series J p θ G := by
  unfold series tower
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : i ≤ J := by simpa using hi
  dsimp only
  rw [pull_add p (hf i h) (hg i h),mul_add]

theorem series_cauchy (hp : Vanish 1 p) (hf : regularRows J θ F) (hg : regularRows J θ G) :
    Match J (series J p θ (cauchy F G)) (series J p θ F * series J p θ G) := by
  unfold series
  refine tower_mul X_vanish ?_
  intro i hi
  let B := fun j u z => F j u z * G (i-j) u z
  have hB (j : ℕ) (hj : j ∈ Finset.range (i+1)) : smoothTwo J θ (B j) := by
    have h := Finset.mem_range.mp hj
    exact (hf j (by omega)).mul (hg (i-j) (by omega))
  change Match (J-i) (pull J p θ (fun u z => ∑ j ∈ Finset.range (i+1), B j u z)) _
  rw [pull_sum p _ hB]
  refine match_sum _ _ _ ?_
  intro j hj
  have h := Finset.mem_range.mp hj
  exact (pull_mul hp (hf j (by omega)) (hg (i-j) (by omega))).lower (Nat.sub_le J i)

theorem series_base (J : ℕ) {p : P} (hp : Vanish 1 p) (θ : ℝ) (F : Rows) :
    (series J p θ F).coeff 0 = F 0 0 θ := by
  rw [series,outer_coeff _ (Nat.zero_le J)]
  simp only [zero_add,Finset.sum_range_one,Nat.sub_zero,pull_base _ hp]

theorem frozen (J : ℕ) {p : P} (hp : Vanish 1 p) (θ : ℝ) (a : ℕ → ℝ → ℂ) :
    Match J (series J p θ (fun i => inAngle (a i)))
      (mixed J p (fun i => nc (a i) θ)) := by
  unfold series mixed
  refine tower_match X_vanish ?_
  intro i _
  rw [pull_inAngle]
  exact scalar_lower hp _ (Nat.sub_le J i)

theorem frozen_sub {F G : Rows} (p : P)
    (hf : regularRows J θ F) (hg : regularRows J θ G) :
    series J p θ F - series J p θ G =
      series J p θ (fun i u z => F i u z - G i u z) := by
  unfold series tower
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' : i ≤ J := by simpa using hi
  rw [← mul_sub]
  congr 1
  unfold pull
  rw [← mixed_sub]
  symm
  apply mixed_congr
  intro n k hn
  have he : row θ (fun u z => F i u z - G i u z) k =ᶠ[𝓝 (0:ℝ)]
      fun u => row θ (F i) k u - row θ (G i) k u := by
    filter_upwards [(hf i hi').1,(hg i hi').1] with u ha hb
    exact nc_sub ha hb (by omega : k ≤ J)
  exact (nc_congr he n).trans
    (nc_sub ((hf i hi').row_at hn) ((hg i hi').row_at hn) le_rfl)

#print axioms regularRows.polynomial
#print axioms regularRows.cauchy
#print axioms regularRows.add
#print axioms series_eval
#print axioms series_congr
#print axioms series_zero
#print axioms series_add
#print axioms series_cauchy
#print axioms series_base
#print axioms frozen
#print axioms frozen_sub
end Helmholtz.Concentration.BTwo.Ge
end
