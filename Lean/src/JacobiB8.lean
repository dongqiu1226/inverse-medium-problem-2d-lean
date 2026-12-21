import NextB1Formulas

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution)
open Helmholtz.WFB1.Rays (gauss)
open scoped Topology unitInterval
set_option maxHeartbeats 2000000

/-- Single geodesic version of the classical conjugate point criterion.
No disk simplicity, positivity of the solution or family bound is assumed. -/
def ConjugateCriterion : Prop :=
  ∀ (n : Medium), ContDiff ℝ 4 n.n →
  ∀ (x v : Plane) (Z : Orbit) (E : Plane → Plane),
    solution n x v Z →
    (∀ w, ∃ Y, solution n x w Y ∧ E w = (Y 1).1) →
    let d := initialSpeed n x v
    0 < d → ∀ (j p : ℝ → ℝ) (t : ℝ), 0 < t →
      j 0 = 0 → p 0 = 1 →
      (∀ r ∈ Icc 0 t, HasDerivAt j (p r) r) →
      (∀ r ∈ Icc 0 t, HasDerivAt p (-(gauss n (Z (r/d)).1 * j r)) r) →
      j t = 0 → ¬ Function.Injective (fderiv ℝ E ((t/d) • v))

theorem jacobi_sign_of_criterion (crit : ConjugateCriterion) : JacobiSignFormula := by
  intro n b _ hd hn x v Z hz inside K J hK hfield
  obtain ⟨hdist,k,j,p,_,hk,hj,hp,h0,h1,rfl⟩ := hfield
  let d := initialSpeed n x v
  have hx : x ∈ closedBall (0 : Plane) b := by
    apply mem_closedBall_zero_iff.mpr
    simpa [hz.1] using inside 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨flow,E,hflow,_,_,hreg⟩ := hd.2.2 x hx
  have he : ∀ w, ∃ Y, solution n x w Y ∧ E w = (Y 1).1 :=
    fun w => ⟨flow w,(hflow w).1,(hflow w).2.2⟩
  have nonzero (t : ℝ) (ht : 0 < t) (htd : t ≤ d) : j t ≠ 0 := by
    intro hzero
    have seg : Icc (0:ℝ) t ⊆ Icc (0:ℝ) d := Icc_subset_Icc_right htd
    have hk' (r : ℝ) (hr : r ∈ Icc 0 t) : k r = gauss n (Z (r/d)).1 := by
      let u : I := ⟨r/d,div_nonneg hr.1 hdist.le,(div_le_one hdist).mpr (seg hr).2⟩
      have hu := (hk u).symm.trans (hK u)
      change k (d*(r/d)) = _ at hu
      rwa [mul_div_cancel₀ _ hdist.ne'] at hu
    have hs := crit n hn x v Z E hz he hdist j p t ht h0 h1
      (fun r hr => hj r (seg hr)) (fun r hr => by rw [← hk' r hr]; exact hp r (seg hr)) hzero
    apply hs
    refine (hreg ((t/d) • v) ?_).2.1
    intro u hu
    rw [← (hflow _).2.1 _ (scale_orbit hz (t/d))]
    exact inside _ ⟨mul_nonneg (div_pos ht hdist).le hu.1,
      mul_le_one₀ ((div_le_one hdist).mpr htd) hu.1 hu.2⟩
  have der : HasDerivAt j 1 0 := by simpa only [h1] using hj 0 ⟨le_rfl,hdist.le⟩
  have sl : Tendsto (slope j 0) (𝓝[>] (0:ℝ)) (𝓝 1) := (hasDerivAt_iff_tendsto_slope.mp der).mono_left (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < slope j 0 u := sl.eventually (Ioi_mem_nhds zero_lt_one)
  have hupp : ∀ᶠ u in 𝓝[>] (0:ℝ), u < d := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hdist)
  have hlo : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hu,hu0,hud⟩ := (hpos.and (hlo.and hupp)).exists
  rw [slope_def_field,h0,sub_zero,sub_zero] at hu
  have hju : 0 < j u := (div_pos_iff_of_pos_right hu0).mp hu
  by_contra! hneg
  have hc : ContinuousOn j (Icc u d) :=
    fun r hr => (hj r ⟨hu0.le.trans hr.1,hr.2⟩).continuousAt.continuousWithinAt
  obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc' hud.le hc ⟨hneg,hju.le⟩
  exact nonzero t (hu0.trans_le ht.1) ht.2 ht0

#print axioms jacobi_sign_of_criterion
end Helmholtz.Simple.Upper.Incoming.Boundary
end
