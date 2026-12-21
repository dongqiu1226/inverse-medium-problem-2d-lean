import GeMoving

/-!
Appendix B.2, lines 2955–2987. Classification C.
Three operations needed by the eikonal system: the bilinear square,
its spatial and angular polarizations, and contraction with a real
velocity. All sums use exactly two spatial directions.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev VRows := Fin 2 → Rows
abbrev HRows := Fin 2 → VRows

def vseries (J : ℕ) (p : P) (θ : ℝ) (F : VRows) : Vec :=
  fun l => series J p θ (F l)

def hseries (J : ℕ) (p : P) (θ : ℝ) (H : HRows) : MatrixJet :=
  fun l => vseries J p θ (H l)

def productRows (F G : VRows) : Rows := fun i u z =>
  cauchy (F 0) (G 0) i u z + cauchy (F 1) (G 1) i u z

def regularV (J : ℕ) (θ : ℝ) (F : VRows) := ∀ l, regularRows J θ (F l)

def equalRows (J : ℕ) (θ : ℝ) (F G : Rows) : Prop :=
  ∀ i ≤ J, ∀ᶠ u in 𝓝 (0:ℝ), F i u =ᶠ[𝓝 θ] G i u

theorem pair_expand (F G : VRows) (i : ℕ) (u z : ℝ) :
    productRows F G i u z = ∑ j ∈ Finset.range (i+1), ∑ l : Fin 2,
      F l j u z * G l (i-j) u z := by
  simp only [productRows,cauchy,Fin.sum_univ_two,Finset.sum_add_distrib]

theorem product_match {J : ℕ} {p : P} {θ : ℝ} {F G : VRows} {E : Rows}
    (hp : Vanish 1 p) (hf : regularV J θ F) (hg : regularV J θ G)
    (he : equalRows J θ E (productRows F G)) :
    Match J (series J p θ E) (dot (vseries J p θ F) (vseries J p θ G)) := by
  have h₀ := (hf 0).cauchy (hg 0)
  have h₁ := (hf 1).cauchy (hg 1)
  rw [series_congr p he]
  unfold productRows
  rw [series_add p h₀ h₁]
  exact (series_cauchy hp (hf 0) (hg 0)).add (series_cauchy hp (hf 1) (hg 1))

theorem product_zero {J : ℕ} {p : P} {θ : ℝ} {F G : VRows}
    (hp : Vanish 1 p) (hf : regularV J θ F) (hg : regularV J θ G)
    (he : equalRows J θ (fun _ _ _ => 0) (productRows F G)) :
    Match J (dot (vseries J p θ F) (vseries J p θ G)) 0 := by
  have h := product_match hp hf hg he
  rw [series_zero] at h
  exact h.symm

def stamp (J : ℕ) (g : ℝ → ℂ) := package J (nc g 0)

def scaleRows (g : ℝ → ℂ) (F : Rows) : Rows := fun i u z => g u * F i u z

theorem regularRows.scale {J : ℕ} {θ : ℝ} {F : Rows} (hf : regularRows J θ F)
    {g : ℝ → ℂ} (hg : SmoothAt J g 0) : regularRows J θ (scaleRows g F) :=
  fun i hi => (smooth_inU θ hg).mul (hf i hi)

theorem series_scale {J : ℕ} {p : P} {θ : ℝ} {F : Rows} {g : ℝ → ℂ}
    (hp : Vanish 1 p) (hg : SmoothAt J g 0) (hf : regularRows J θ F) :
    Match J (series J p θ (scaleRows g F)) (stamp J g * series J p θ F) := by
  unfold series tower
  rw [Finset.mul_sum]
  refine match_sum _ _ _ ?_
  intro i hi
  have h := pull_mul hp (smooth_inU θ hg) (hf i (by simpa using hi))
  rw [pull_inU] at h
  rw [mul_left_comm (stamp J g)]
  exact (Match.refl _ _).mul h

abbrev Momentum := Fin 2 → ℝ → ℂ

def vStamp (J : ℕ) (v : Momentum) : Vec := fun l => stamp J (v l)

def contract (v : Momentum) (F : VRows) : Rows :=
  fun i u z => v 0 u * F 0 i u z + v 1 u * F 1 i u z

def along (g : ℝ → ℂ) (v : Momentum) (F : VRows) := scaleRows g (contract v F)

theorem series_along {J : ℕ} {p : P} {θ : ℝ} {F : VRows}
    {g : ℝ → ℂ} {v : Momentum}
    (hp : Vanish 1 p) (hg : SmoothAt J g 0) (hv : ∀ l, SmoothAt J (v l) 0)
    (hf : regularV J θ F) :
    Match J (series J p θ (along g v F))
      (stamp J g * dot (vseries J p θ F) (vStamp J v)) := by
  have h₀ := (hf 0).scale (hv 0)
  have h₁ := (hf 1).scale (hv 1)
  have h : regularRows J θ (contract v F) := h₀.add h₁
  refine (series_scale hp hg h).trans ((Match.refl _ _).mul ?_)
  have he : series J p θ (contract v F) =
      series J p θ (scaleRows (v 0) (F 0)) + series J p θ (scaleRows (v 1) (F 1)) :=
    series_add p h₀ h₁
  rw [he,dot]
  unfold vseries vStamp
  rw [mul_comm (series J p θ (F 0)),mul_comm (series J p θ (F 1))]
  exact (series_scale hp (hv 0) (hf 0)).add (series_scale hp (hv 1) (hf 1))

theorem trace_along {J : ℕ} {p : P} {θ : ℝ} {Y : Family} {F : ℝ → VRows}
    {g : ℝ → ℝ → ℂ} {v : ℝ → Momentum} (hp : Vanish 1 p)
    (hg : ∀ t ∈ interiorTime, SmoothAt J (g t) 0)
    (hv : ∀ t ∈ interiorTime, ∀ l, SmoothAt J (v t l) 0)
    (hf : ∀ t ∈ interiorTime, regularV J θ (F t))
    (ht : ∀ i ≤ J, TableTrace J θ (fun t => Y t i)
      (fun t => along (g t) (v t) (F t) i)) :
    Trace J (fun t => series J p θ (Y t))
      (fun t => stamp J (g t) * dot (vseries J p θ (F t)) (vStamp J (v t))) := by
  have h := trace_series (G := fun t => along (g t) (v t) (F t)) (F := Y) hp ht
  exact h.replace fun t hs => series_along hp (hg t hs) (hv t hs) (hf t hs)

#print axioms pair_expand
#print axioms product_match
#print axioms product_zero
#print axioms regularRows.scale
#print axioms series_scale
#print axioms series_along
#print axioms trace_along
end Helmholtz.Concentration.BTwo.Ge
end
