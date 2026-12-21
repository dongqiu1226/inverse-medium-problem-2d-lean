import P1S5ExteriorTests

/-!
Class C, Lemma 5.5, source/main.tex 1667–1678.
A physical characterization of the orthogonal complement of the
regular exterior tests. Real tests outside the closed disk and
imaginary tests everywhere are needed.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data Set MeasureTheory FourierTransform Metric
open scoped SchwartzMap ContDiff InnerProductSpace
set_option maxHeartbeats 1100000

theorem exterior_testing {g : State} (hg : 𝓕 g ∈ exteriorSpaceᗮ)
    {U : Set Plane} (hU : IsOpen U) (L : ℂ →L[ℝ] ℝ) (z : ℂ)
    (hp : ∀ (x : ℝ) (y : ℂ), inner ℝ ((x:ℂ)*z) y = x * L y)
    (hs : ∀ x ∈ ball (0:Plane) 1, x ∈ U → z.re = 0) :
    ∀ᵐ x ∂volume, x ∈ U → L (g x) = 0 := by
  have hloc := ((Lp.memLp g).locallyIntegrable (by norm_num)).locallyIntegrableOn U
  apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (L.locallyIntegrableOn_comp hloc)
  intro f hd hc hu
  let u := testWave f hd hc z
  have he (x : Plane) (hx : x ∈ ball (0:Plane) 1) : (u x).re = 0 := by
    change ((f x:ℂ) * z).re = 0
    by_cases hz : f x = 0
    · simp [hz]
    have hm : x ∈ U := hu (subset_closure (show x ∈ Function.support f from hz))
    simp [Complex.mul_re,hs x hx hm]
  have hh := (Submodule.mem_orthogonal _ _).mp hg _ (exterior_wave he)
  rw [real_plancherel,L2.inner_def] at hh
  refine (integral_congr_ae ?_).trans hh
  filter_upwards [u.coeFn_toLp 2] with x hx
  rw [hx]
  exact (hp (f x) (g x)).symm

theorem exterior_annihilator {k : State} (hk : k ∈ exteriorSpaceᗮ) :
    ∃ v : Contrast, Supported v ∧ k = freq v := by
  let g : State := 𝓕⁻ k
  have he : 𝓕 g = k := fourier_fourierInv_eq _
  have hg : 𝓕 g ∈ exteriorSpaceᗮ := he.symm ▸ hk
  have hi : ∀ᵐ x ∂volume, (g x).im = 0 := by
    have h := exterior_testing hg isOpen_univ Complex.imCLM Complex.I
      (fun x y => by
        rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
        simp [Complex.mul_re,Complex.mul_im,mul_comm]) (fun _ _ _ => rfl)
    filter_upwards [h] with x hx
    exact hx (mem_univ _)
  have hr := exterior_testing hg (isClosed_closedBall (x := (0:Plane)) (ε := 1)).isOpen_compl
    Complex.reCLM 1 (fun x y => by rw [mul_one,real_complex_pair]; rfl)
    (fun x hx hu => (hu (ball_subset_closedBall hx)).elim)
  let v := Complex.reCLM.compLp g
  have hv : (v : Plane → ℝ) =ᵐ[volume] fun x => (g x).re := Complex.reCLM.coeFn_compLp g
  have hb : ∀ᵐ x : Plane ∂volume, x ∉ sphere (0:Plane) 1 := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Plane) 1
  refine ⟨v,?_,?_⟩
  · filter_upwards [hv,hr,hb] with x hx hr' hb'
    intro hn
    rw [hx]
    apply hr'
    have hne : ‖x‖ ≠ 1 := by simpa using hb'
    simpa using lt_of_le_of_ne hn (Ne.symm hne)
  have hsame : (Complex.ofRealCLM.compLp v : State) = g := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp v,hv,hi] with x h₁ h₂ h₃
    rw [h₁,h₂]
    exact Complex.ext rfl h₃.symm
  rw [freq,hsame,he]

theorem exterior_density : ExteriorDensity := by
  intro k hk
  change k ∈ exteriorSpace.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro y hy
  obtain ⟨v,hv,rfl⟩ := exterior_annihilator hy
  exact hk v hv

#print axioms exterior_testing
#print axioms exterior_annihilator
#print axioms exterior_density
end Helmholtz.Interfaces.RayCompactness
end
