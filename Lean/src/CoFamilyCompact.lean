import CoMovingSigned

/-! Lemma 4.5. Image of the Cartesian product with a whole interval of
radii. Taking r = 0 puts the original problem in the same family. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Paper.SmoothFamily
open Helmholtz.Concentration
open Helmholtz.Concentration.Virial (flatOutside)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (NearBall LocalPotential)
open Helmholtz.WaveWindow.Control
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {N Z : Set Coef} {μ : Measure Plane} [IsProbabilityMeasure μ] {a D δ : ℝ}

def thickening (μ : Measure Plane) (N : Set Coef) (δ : ℝ) : Set Coef :=
  {m | ∃ n ∈ N, ∃ r ∈ Icc 0 δ, mollify μ r n = m}

theorem subset_thickening (hδ : 0 ≤ δ) : N ⊆ thickening μ N δ :=
  fun n hn ↦ ⟨n,hn,0,⟨le_rfl,hδ⟩,mollify_zero μ n⟩

theorem thickening_compact (hc : LimitCompact N Z)
    (hn : ∀ n ∈ N, FirstBound n D ∧ flatOutside n 1)
    (hz : ∀ n ∈ Z, FirstBound n D ∧ flatOutside n 1) (δ : ℝ) :
    LimitCompact (thickening μ N δ) (thickening μ Z δ) := by
  intro u hu
  choose v hv s hs he using hu
  obtain ⟨j,hj,m,hm,ht⟩ := hc v hv
  obtain ⟨r,hr,φ,hφ,hf⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=δ)).tendsto_subseq
    (x:=s ∘ j) (fun i ↦ hs (j i))
  refine ⟨j ∘ φ,hj.comp hφ,mollify μ r m,⟨m,hm,r,hr,rfl⟩,?_⟩
  have heq : u ∘ (j ∘ φ) = fun i ↦ mollify μ (s (j (φ i))) (v (j (φ i))) :=
    funext fun i ↦ (he (j (φ i))).symm
  rw [heq]
  exact signed_converges (f:=fun i ↦ v (j (φ i))) (fun i ↦ hn _ (hv _))
    (hz _ hm) (Tends_subseq ht hφ.tendsto_atTop) μ hf

theorem limit_three_eligible {m n : Coef} {ε : ℝ}
    (hm : ∀ x, a ≤ m x) (hn : ContDiff ℝ 1 n) (hf : flatOutside n (3/2))
    (ha : 0 < a) (he : ε ≤ a/2) (hc : NearBall m n 3 ε)
    (hu : a ≤ 1) : Eligible (a/2) n := by
  refine ⟨hn,?_,hf⟩
  intro y
  by_cases hy : ‖y‖ ≤ 3
  · have h := (abs_le.mp (hc y hy).1).1
    linarith [hm y]
  rw [hf y (by linarith)]
  linarith

theorem near_zero_eventually {f : ℕ → Coef} {m : Coef} {s : ℕ → ℝ}
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (ha : 0 < a) (hu : a ≤ 1)
    (hf : ∀ i, FirstBound (f i) D ∧ flatOutside (f i) 1)
    (hm : FirstBound m D ∧ flatOutside m 1) (hm' : ∀ x, a ≤ m x)
    (hp : LocalThree m) (ht : TendsOnThree f m)
    (hs : Tendsto s atTop (𝓝 0)) (hs' : ∀ i, 0 ≤ s i) :
    ∀ᶠ i in atTop, Eligible (a/2) (mollify μ (s i) (f i)) ∧
      LocalThree (mollify μ (s i) (f i)) := by
  obtain ⟨ε,he,h⟩ := local_three_near hp
  have hl := signed_converges hf hm ht μ hs
  rw [mollify_zero] at hl
  filter_upwards [hl ε he,hl (a/2) (by positivity),hs.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi hj hb
  refine ⟨limit_three_eligible hm' (signed_smooth (hf i).1 μ _) ?_ ha le_rfl hj hu,h _ hi⟩
  intro y hy
  exact mollify_exterior hμ (hs' i) (hf i).2 (by linarith)

#print axioms subset_thickening
#print axioms thickening_compact
#print axioms limit_three_eligible
#print axioms near_zero_eventually
end Helmholtz.Paper.SmoothFamily
end
