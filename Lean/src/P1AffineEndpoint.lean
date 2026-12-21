import GeTravelAll

/- B.2. Keep the classical simple-disk geodesic in its usual affine
parameter and cotangent variables. The normalization to unit energy
and the lapse in the paper are consequences, including at both ends. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

def AffineDisk : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, 2 ≤ r → ∀ M : MetricFamily, WindowC (r+1) M →
    NearFlat δ M → (∀ z ∈ U, ∀ u ∈ Window, 0 < M z u) →
    ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' →
      ∃ (x P : Trajectory) (d : ℝ → ℝ),
        RayC r x ∧ RayC r P ∧ (∀ u ∈ Window, NearC r d u) ∧
        (∀ u ∈ Window, x 0 u = z ∧ x 1 u = z' ∧ 0 < d u ∧ d u = travel M z z' u) ∧
        (∀ t ∈ seg, ∀ u ∈ Window, x t u ∈ K ∧ ‖P t u‖^2 = M (x t u) u * d u ^ 2) ∧
        (∀ t ∈ interiorTime, ∀ u ∈ Window,
          HasDerivAt (fun s => x s u) ((M (x t u) u)⁻¹ • P t u) t ∧
          ∀ l : Fin 2, HasDerivAt (fun s => P s u l)
            (d u ^ 2 / (2 * M (x t u) u) *
              fderiv ℝ (familyAt M u) (x t u) (basisVec l)) t)

theorem simple_of_affine (ha : AffineDisk) : SimpleEndpoint := by
  obtain ⟨δ,hδ,H⟩ := ha
  refine ⟨δ,hδ,?_⟩
  intro r hr M hM hf hp z hz z' hz' hne
  obtain ⟨x,P,d,hx,hP,hd,he,hk,hv⟩ := H r hr M hM hf hp z hz z' hz' hne
  have hpos (t : ℝ) (ht : t ∈ seg) (u : ℝ) (hu : u ∈ Window) :
      0 < M (x t u) u := hp _ (K_sub_U (hk t ht u hu).1) u hu
  have hdist (u : ℝ) (hu : u ∈ Window) := (he u hu).2.2.1
  have hd' (t u : ℝ) (hu : u ∈ Window) :
      NearC r (fun y : Time => d y.2) (t,u) :=
    (hd u hu).comp (f := fun y : Time => y.2) (NearC.of_contDiff contDiff_snd _)
  refine ⟨x,fun t u => (d u)⁻¹ • P t u,fun t u => d u / M (x t u) u,
    hx,?_,?_,fun u hu => ⟨(he u hu).1,(he u hu).2.1⟩,?_,?_⟩
  · intro t ht u hu
    have hn := (hd' t u hu).at_point.continuousAt.eventually_ne (hdist u hu).ne'
    filter_upwards [hd' t u hu, hP t ht u hu, hn] with y hy hyP hne'
    exact (hy.inv hne').smul hyP
  · intro t ht u hu
    have hcomp : NearC r (fun y : Time => (track x y,y.2)) (t,u) := by
      filter_upwards [hx t ht u hu] with y hy
      exact hy.prodMk contDiffAt_snd
    have hm := ((hM _ (K_sub_U (hk t ht u hu).1) u hu).mono
      (Nat.le_succ r)).comp (f := fun y : Time => (track x y,y.2)) hcomp
    have hn := hm.at_point.continuousAt.eventually_ne (hpos t ht u hu).ne'
    filter_upwards [hd' t u hu,hm,hn] with y hy hym hne'
    exact hy.div hym hne'
  · intro t ht u hu
    have hd0 := hdist u hu
    have hm0 := hpos t ht u hu
    refine ⟨(hk t ht u hu).1,?_,?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd0), mul_pow,
        (hk t ht u hu).2]
      field_simp
    · rw [div_mul_cancel₀ _ hm0.ne', (he u hu).2.2.2]
  · intro t ht u hu
    have hd0 := hdist u hu
    have hm0 := hpos t (Ioo_subset_Icc_self ht) u hu
    obtain ⟨h₁,h₂⟩ := hv t ht u hu
    constructor
    · unfold positionLaw track
      dsimp only
      rw [smul_smul, show d u / M (x t u) u * (d u)⁻¹ = (M (x t u) u)⁻¹ by field_simp]
      exact h₁
    · intro l
      change HasDerivAt (fun s => (d u)⁻¹ * P s u l) _ t
      convert! (h₂ l).const_mul (d u)⁻¹ using 1
      field_simp

theorem travel_all_affine (ha : AffineDisk) {J : ℕ} {m : ℝ}
    {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}
    (hi : TravelInput J m μ Φ) : TravelConclusion J μ Φ :=
  travel_all (simple_of_affine ha) hi

#print axioms simple_of_affine
#print axioms travel_all_affine
end Helmholtz.Concentration.BTwo.Ge
end
