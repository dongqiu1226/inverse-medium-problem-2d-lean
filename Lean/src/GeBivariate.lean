import GeRegular

/-!
Appendix B.2, lines 2952–2987. Classification C.
The first variable is the real metric parameter, the second a real
angular coordinate. Only the resulting finite table is evaluated
at a complex correction.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Two := ℝ → ℝ → ℂ

def row (θ : ℝ) (f : Two) (n : ℕ) (u : ℝ) := nc (f u) θ n

def data (θ : ℝ) (f : Two) : Table := fun i n => nc (row θ f n) 0 i

def smoothTwo (J : ℕ) (θ : ℝ) (f : Two) : Prop :=
  (∀ᶠ u in 𝓝 (0:ℝ), SmoothAt J (f u) θ) ∧
  ∀ n ≤ J, SmoothAt (J-n) (row θ f n) 0

def pull (J : ℕ) (p : P) (θ : ℝ) (f : Two) : P := mixed J p (data θ f)

variable {J : ℕ} {θ : ℝ} {f g : Two} {p : P}

theorem smoothTwo.lower (hf : smoothTwo J θ f) {i : ℕ} (hi : i ≤ J) :
    smoothTwo i θ f := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1] with u hu
    exact hu.lower hi
  · intro n hn
    exact (hf.2 n (hn.trans hi)).lower (by omega)

theorem smoothTwo.row_at (hf : smoothTwo J θ f) {n i : ℕ} (hi : i+n ≤ J) :
    SmoothAt i (row θ f n) 0 := (hf.2 n (by omega)).lower (by omega)

theorem smoothTwo.mul (hf : smoothTwo J θ f) (hg : smoothTwo J θ g) :
    smoothTwo J θ (fun u z => f u z * g u z) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1,hg.1] with u hu hv
    exact hu.mul hv
  · intro n hn
    have h : SmoothAt (J-n) (fun u => ∑ k ∈ Finset.range (n+1),
        row θ f k u * row θ g (n-k) u) 0 := by
      refine smooth_sum _ (F := fun k u => row θ f k u * row θ g (n-k) u) ?_
      intro k hk
      have h₀ := Finset.mem_range.mp hk
      exact (hf.row_at (by omega : (J-n)+k ≤ J)).mul
        (hg.row_at (by omega : (J-n)+(n-k) ≤ J))
    apply h.congr
    filter_upwards [hf.1,hg.1] with u hu hv
    exact nc_mul hu hv hn

theorem smoothTwo.add (hf : smoothTwo J θ f) (hg : smoothTwo J θ g) :
    smoothTwo J θ (fun u z => f u z + g u z) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1,hg.1] with u hu hv
    exact hu.add hv
  · intro n hn
    apply ((hf.2 n hn).add (hg.2 n hn)).congr
    filter_upwards [hf.1,hg.1] with u hu hv
    exact nc_add hu hv hn

theorem smoothTwo_sum {ι : Type*} (s : Finset ι) {F : ι → Two}
    (h : ∀ i ∈ s, smoothTwo J θ (F i)) :
    smoothTwo J θ (fun u z => ∑ i ∈ s, F i u z) := by
  have h₀ : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i ∈ s, SmoothAt J (F i u) θ :=
    finite_near s fun i hi => (h i hi).1
  refine ⟨?_,?_⟩
  · filter_upwards [h₀] with u hu
    exact smooth_sum s (F := fun i => F i u) hu
  · intro n hn
    apply (smooth_sum s (F := fun i => row θ (F i) n) (fun i hi => (h i hi).2 n hn)).congr
    filter_upwards [h₀] with u hu
    exact nc_sum s (F := fun i => F i u) hu hn

theorem data_product (hf : smoothTwo J θ f) (hg : smoothTwo J θ g)
    {i n : ℕ} (hi : i+n ≤ J) :
    data θ (fun u z => f u z * g u z) i n = convol (data θ f) (data θ g) i n := by
  let B := fun k u => row θ f k u * row θ g (n-k) u
  have h₁ : row θ (fun u z => f u z * g u z) n =ᶠ[𝓝 (0:ℝ)]
      (fun u => ∑ k ∈ Finset.range (n+1), B k u) := by
    filter_upwards [hf.1,hg.1] with u hu hv
    exact nc_mul hu hv (by omega : n ≤ J)
  have h₂ (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      SmoothAt i (row θ f k) 0 ∧ SmoothAt i (row θ g (n-k)) 0 := by
    have h₀ := Finset.mem_range.mp hk
    exact ⟨hf.row_at (by omega),hg.row_at (by omega)⟩
  rw [data,nc_congr h₁ i,nc_sum _ (F := B) (fun k hk => (h₂ k hk).1.mul (h₂ k hk).2)
    (le_refl i),convol,Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k hk
  exact nc_mul (h₂ k hk).1 (h₂ k hk).2 le_rfl

theorem pull_mul (hp : Vanish 1 p) (hf : smoothTwo J θ f) (hg : smoothTwo J θ g) :
    Match J (pull J p θ (fun u z => f u z * g u z)) (pull J p θ f * pull J p θ g) := by
  unfold pull
  rw [mixed_congr p (a := data θ (fun u z => f u z * g u z))
    (b := convol (data θ f) (data θ g)) (fun _ _ hi => data_product hf hg hi)]
  exact mixed_mul hp _ _

theorem pull_add (p : P) (hf : smoothTwo J θ f) (hg : smoothTwo J θ g) :
    pull J p θ (fun u z => f u z + g u z) = pull J p θ f + pull J p θ g := by
  unfold pull
  rw [← mixed_add]
  apply mixed_congr
  intro i n hi
  have h : row θ (fun u z => f u z + g u z) n =ᶠ[𝓝 (0:ℝ)]
      fun u => row θ f n u + row θ g n u := by
    filter_upwards [hf.1,hg.1] with u hu hv
    exact nc_add hu hv (by omega : n ≤ J)
  exact (nc_congr h i).trans (nc_add (hf.row_at hi) (hg.row_at hi) le_rfl)

theorem pull_sum {ι : Type*} (p : P) (s : Finset ι) {F : ι → Two}
    (h : ∀ i ∈ s, smoothTwo J θ (F i)) :
    pull J p θ (fun u z => ∑ i ∈ s, F i u z) = ∑ i ∈ s, pull J p θ (F i) := by
  unfold pull
  rw [← mixed_sum J p s (fun i => data θ (F i))]
  apply mixed_congr
  intro i n hi
  have h₁ : row θ (fun u z => ∑ a ∈ s, F a u z) n =ᶠ[𝓝 (0:ℝ)]
      fun u => ∑ a ∈ s, row θ (F a) n u := by
    have h₀ : ∀ᶠ u in 𝓝 (0:ℝ), ∀ a ∈ s, SmoothAt J (F a u) θ :=
      finite_near s fun a ha => (h a ha).1
    filter_upwards [h₀] with u hu
    exact nc_sum s (F := fun a => F a u) hu (by omega : n ≤ J)
  exact (nc_congr h₁ i).trans (nc_sum s (F := fun a => row θ (F a) n)
    (fun a ha => (h a ha).row_at hi) le_rfl)

#print axioms smoothTwo.lower
#print axioms smoothTwo.row_at
#print axioms smoothTwo.mul
#print axioms smoothTwo.add
#print axioms smoothTwo_sum
#print axioms data_product
#print axioms pull_mul
#print axioms pull_add
#print axioms pull_sum
end Helmholtz.Concentration.BTwo.Ge
end
