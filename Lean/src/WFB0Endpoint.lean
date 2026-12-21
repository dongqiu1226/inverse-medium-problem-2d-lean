import WFBAffineNext
import WFB0Length
import WFB0Energy
import P1S5Affine59

/- The remaining boundary value problem only asks for a regular solution
of the affine ODE, with the velocity bound furnished by the small ball.
There is no distance, minimization, energy or travel-time hypothesis. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Set Metric Filter
open scoped Topology RealInnerProductSpace

def Shooting : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, 2 ≤ r → ∀ M : MetricFamily, WindowC (r+1) M →
    NearFlat δ M → (∀ z ∈ U, ∀ u ∈ Window, 0 < M z u) →
    ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' →
      ∃ x P : Trajectory, RayC r x ∧ RayC r P ∧
        ∀ u ∈ Window, x 0 u = z ∧ x 1 u = z' ∧
          Shot (familyAt M u) (fun t => x t u) (fun t => P t u)

theorem affine_of_shooting (h : Shooting) : AffineDisk := by
  obtain ⟨δ,hδ,H⟩ := h
  refine ⟨min δ (1/1024),lt_min hδ (by norm_num),?_⟩
  intro r hr M hM hf hp z hz z' hz' hne
  obtain ⟨x,P,hx,hP,he⟩ := H r hr M hM (hf.restrict (min_le_left _ _)) hp z hz z' hz' hne
  let E := fun u => ‖P 0 u‖^2 / M z u
  let d := fun u => Real.sqrt (E u)
  have hflat (u : ℝ) (hu : u ∈ Window) :=
    NearFlat.flatOnDisk hr (hf.restrict (min_le_right _ _)) hM u hu
  have hm (u : ℝ) (hu : u ∈ Window) (y : Plane) (hy : y ∈ K) :
      DifferentiableAt ℝ (familyAt M u) y :=
    ((hM _ (K_sub_U hy) _ hu).comp (f := fun w : Plane => (w,u))
      (NearC.of_contDiff (contDiff_id.prodMk contDiff_const) _)).diff (by omega)
  have hn (u : ℝ) (hu : u ∈ Window) : x 0 u ≠ x 1 u := by
    rw [(he u hu).1,(he u hu).2.1]
    exact hne
  have hE (u : ℝ) (hu : u ∈ Window) :
      E u = initialEnergy (familyAt M u) (fun t => x t u) (fun t => P t u) := by
    simp only [E,initialEnergy,familyAt,(he u hu).1]
  have hpos (u : ℝ) (hu : u ∈ Window) : 0 < E u := by
    rw [hE u hu]
    exact (he u hu).2.2.positive (hflat u hu) (hm u hu) (hn u hu)
  have ha (u : ℝ) (hu : u ∈ Window) :
      AffineArc (familyAt M u) (fun t => x t u) (fun t => P t u) (d u) := by
    unfold d
    rw [hE u hu]
    exact (he u hu).2.2.arc (hflat u hu) (hm u hu) (hn u hu)
  refine ⟨x,P,d,hx,hP,?_,?_,?_,?_⟩
  · intro u hu
    have h₁ : NearC r (P 0) u :=
      (hP 0 (left_mem_Icc.mpr zero_le_one) u hu).comp
        (f := fun s : ℝ => ((0:ℝ),s)) (NearC.of_contDiff (contDiff_const.prodMk contDiff_id) u)
    have h₂ : NearC r (M z) u :=
      ((hM _ (K_sub_U hz) _ hu).mono (Nat.le_succ r)).comp
        (f := fun s : ℝ => (z,s)) (NearC.of_contDiff (contDiff_const.prodMk contDiff_id) u)
    have h₃ : NearC r E u := by
      filter_upwards [h₁,h₂,h₂.at_point.continuousAt.eventually_ne (hp z (K_sub_U hz) u hu).ne']
        with a h1 h2 hne'
      exact (h1.norm_sq ℝ).div h2 hne'
    filter_upwards [h₃,h₃.at_point.continuousAt.eventually_ne (hpos u hu).ne'] with a h3 hn'
    exact h3.sqrt hn'
  · intro u hu
    refine ⟨(he u hu).1,(he u hu).2.1,Real.sqrt_pos.mpr (hpos u hu),?_⟩
    have hmin := (ha u hu).minimum (hflat u hu) (Real.sqrt_nonneg _)
    rw [(he u hu).1,(he u hu).2.1] at hmin
    exact hmin
  · intro t ht u hu
    refine ⟨(ha u hu).curve.2.2.2 ht,?_⟩
    have hh := (he u hu).2.2.pairing t ht
    have hh' := (ha u hu).energy t ht
    rw [hh,hh',norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold familyAt
    ring
  intro t ht u hu
  have hm' := hp _ (K_sub_U ((ha u hu).curve.2.2.2 (inside ht))) u hu
  obtain ⟨hpair,D,hD,hforce⟩ := (ha u hu).law t ht
  constructor
  · rw [hpair]
    unfold familyAt
    rw [inv_smul_smul₀ hm'.ne']
    exact Virial.interior_velocity (ha u hu).curve ht
  intro l
  have hh := (innerSL ℝ (basisVec l)).hasFDerivAt.comp_hasDerivAt t hD
  have hb (w : Plane) : (innerSL ℝ (basisVec l)) w = w l := by
    change inner ℝ (basisVec l) w = _
    rw [real_inner_comm,inner_basis]
  simp only [Function.comp_def,hb] at hh
  convert! hh using 1
  have hv := hforce (basisVec l)
  rw [inner_basis] at hv
  rw [(ha u hu).energy t (inside ht)]
  unfold familyAt at hv ⊢
  field_simp
  <;> nlinarith [congrArg (fun a => M (x t u) u * a) hv]

theorem simple_of_shooting (h : Shooting) : SimpleEndpoint :=
  simple_of_affine (affine_of_shooting h)

#print axioms affine_of_shooting
#print axioms simple_of_shooting
end Helmholtz.Concentration.BTwo.Ge
end

