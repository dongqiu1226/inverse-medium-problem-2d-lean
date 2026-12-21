import GeScalarTaylor

/-!
Appendix B.2, lines 2959–2965 and 3001. Classification C.
Under s = h λ every coefficient of the original Taylor polynomial
is h^j times the corresponding scaled coefficient. This verifies the
same distance infimum and parameter normalization at both endpoints.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {N i : ℕ} {f : ℝ → ℝ} {s h : ℝ}

theorem scale_iterate (hc : NearC N f (h*s)) (hi : i ≤ N) :
    iteratedDeriv i (fun u ↦ f (h*u)) s = h^i * iteratedDeriv i f (h*s) := by
  induction i generalizing s with
  | zero => simp
  | succ i ih =>
    have hu : HasDerivAt (fun u : ℝ ↦ h*u) h s := by
      simpa using (hasDerivAt_id' s).const_mul h
    have he : iteratedDeriv i (fun u ↦ f (h*u)) =ᶠ[𝓝 s]
        (fun u ↦ h^i * iteratedDeriv i f (h*u)) := by
      filter_upwards [hu.continuousAt.eventually hc.around] with u hv
      exact ih hv (by omega)
    have hd := (line_regular (f := f) straight_id hc).self_of_nhds i (by omega)
    have hg := ((hd.hasDerivAt.comp s hu).const_mul (h^i)).deriv
    rw [iteratedDeriv_succ,he.deriv_eq,iteratedDeriv_succ]
    exact hg.trans (by rw [pow_succ]; ring)

theorem scale_coefficient (hc : NearC N f 0) (hi : i ≤ N) (h : ℝ) :
    distanceCoeff (fun u ↦ f (h*u)) i = h^i * rc f 0 i := by
  have hc₀ : NearC N f (h*0) := by simpa using hc
  rw [distanceCoeff,scale_iterate hc₀ hi,mul_zero,rc]
  ring

theorem scale_sum {J : ℕ} {μ : MetricJet} {z z' : Plane}
    (hh : 0 < h) (hc : NearC (J+1) (travel (scaledMetric μ J h) z z') 0) :
    (∑ j ∈ Finset.range (J+1), distanceCoeff (diskDistance μ J z z') j) =
      polyAt (travel (scaledMetric μ J h) z z') J h := by
  have he : diskDistance μ J z z' = fun u ↦ travel (scaledMetric μ J h) z z' (h*u) :=
    funext (fun u ↦ (pull_distance μ J hh z z' u).symm)
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  exact scale_coefficient hc (Finset.mem_range.mp hj).le h

theorem scale_error {J : ℕ} {μ : MetricJet} {z z' : Plane} {B : ℝ}
    (hh : 0 < h) (hB : 0 ≤ B)
    (hc : ∀ s ∈ Icc 0 h, NearC (J+1) (travel (scaledMetric μ J h) z z') s)
    (hd : ∀ s ∈ Icc 0 h, |rc (travel (scaledMetric μ J h) z z') s (J+1)| ≤ B) :
    let d := diskDistance μ J z z'
    |d 1 - ∑ j ∈ Finset.range (J+1),distanceCoeff d j| ≤
      ((J+1).factorial:ℝ)*B*h^(J+1) := by
  dsimp only
  rw [scale_sum hh (hc 0 ⟨le_rfl,hh.le⟩),← pull_distance μ J hh z z' 1,mul_one]
  exact scalar_taylor hh hB hc hd

#print axioms scale_iterate
#print axioms scale_coefficient
#print axioms scale_sum
#print axioms scale_error
end Helmholtz.Concentration.BTwo.Ge
end
