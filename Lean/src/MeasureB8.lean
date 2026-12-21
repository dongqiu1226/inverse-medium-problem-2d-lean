import NextB1Formulas

/-! Uniformity, the choice of the collar, and the support of the measured
source are absent from the two single-metric change-of-variables inputs.
The classical inputs use open flight times and optical area. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.MeasureB8
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution)
open Helmholtz.WFB1.Jacobi (Path FieldAt)
open Helmholtz.WFB1.Rays (gauss)
open scoped Topology Real ContDiff ENNReal unitInterval
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

def openTimes {α : Type} (d : α → ℝ) : Set (α × ℝ) :=
  {z | z.2 ∈ Ioo 0 (d z.1)}

/-- Each time fibre can lose its endpoints independently of the others. -/
theorem fibre_restrict {α : Type} [MeasurableSpace α] (μ : Measure α)
    {S T : Set (α × ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (he : ∀ a, (Prod.mk a ⁻¹' S) =ᵐ[volume] (Prod.mk a ⁻¹' T)) :
    (μ.prod volume).restrict S = (μ.prod volume).restrict T := by
  ext1 U hU
  rw [Measure.restrict_apply hU,Measure.restrict_apply hU,
    Measure.prod_apply (hU.inter hS),Measure.prod_apply (hU.inter hT)]
  apply lintegral_congr_ae
  refine Eventually.of_forall fun a => measure_congr ?_
  rw [preimage_inter,preimage_inter]
  exact (show (Prod.mk a ⁻¹' U) =ᵐ[volume] (Prod.mk a ⁻¹' U) from EventuallyEq.rfl).inter (he a)

/-- The first-exit function need not have a measurable extension off the
incoming window. Measurability of its closed subgraph suffices. -/
theorem open_flight_measurable {n : Medium} {τ : ExitTimes}
    (h : MeasurableSet (flightDomain n τ)) : MeasurableSet (openTimes (τ n)) := by
  have eq : openTimes (τ n) =
      ⋃ r : ℚ, {z : (ℝ × ℝ) × ℝ | 0 < z.2 ∧ z.2 < (r:ℝ) ∧
        (z.1,(r:ℝ)) ∈ flightDomain n τ} := by
    ext z
    simp only [openTimes,mem_ofPred_eq,mem_Ioo,mem_iUnion]
    constructor
    · rintro ⟨ht,he⟩
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn he
      exact ⟨r,ht,hr,(ht.trans hr).le,hr'.le⟩
    rintro ⟨r,ht,hr,hr'⟩
    exact ⟨ht,hr.trans_le hr'.2⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro r
  exact (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_const).inter
      (h.preimage (measurable_fst.prodMk measurable_const)))

/-- Classical polar area formula in optical volume, with no exit endpoint. -/
def OpticalPolarArea : Prop :=
  ∀ (n : Medium) (b : ℝ), 1 < b → SimpleDisc n b → ContDiff ℝ 4 n.n →
    ∀ (x : Plane), ‖x‖ < b → ∀ (e : Bool) (Z : ℝ → Orbit) (d : ℝ → ℝ)
      (j : Plane → ℝ),
    (∀ θ, solution n x (orientedV n x e θ) (Z θ)) →
    (∀ θ, 0 < d θ ∧ ‖(Z θ (d θ)).1‖ = b ∧
      ∀ u ∈ Ioo 0 (d θ), ‖(Z θ u).1‖ < b) →
    Measurable d → Measurable (fun p : Fan => (Z p.1 p.2).1) → Measurable j →
    (∀ θ, ∀ t ∈ Ioo 0 (d θ), ∃ K : Path,
      (∀ s : I, K s = gauss n (Z θ (t*s)).1) ∧ FieldAt t K (j (Z θ t).1)) →
    Measure.map (fun p : Fan => (Z p.1 p.2).1)
      ((rayVolume.restrict (openTimes d)).withDensity (fun p =>
        ENNReal.ofReal (j (Z p.1 p.2).1))) =
      (diskArea b).withDensity (fun y => ENNReal.ofReal (n.n y))

theorem undo_density {n : Medium} {b : ℝ} {Y : Fan → Plane}
    {j : Plane → ℝ} {μ : Measure Fan} (hY : Measurable Y) (hj : Measurable j)
    (h : Measure.map Y (μ.withDensity (fun p => ENNReal.ofReal (j (Y p)))) =
      (diskArea b).withDensity (fun y => ENNReal.ofReal (n.n y))) :
    Measure.map Y (μ.withDensity (fun p => ENNReal.ofReal (j (Y p) / n.n (Y p)))) =
      diskArea b := by
  let W : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (n.n y)
  let J : Fan → ℝ≥0∞ := fun p => ENNReal.ofReal (j (Y p))
  let V : Plane → ℝ≥0∞ := fun y => (W y)⁻¹
  have hw : Measurable W := n.cont.measurable.ennreal_ofReal
  have hj' : Measurable J := (hj.comp hY).ennreal_ofReal
  have hv : Measurable V := hw.inv
  have split : (fun p => ENNReal.ofReal (j (Y p) / n.n (Y p))) = J * (V ∘ Y) := by
    funext p
    rw [ENNReal.ofReal_div_of_pos (n.pos _),div_eq_mul_inv]; rfl
  rw [split,withDensity_mul μ hj' (hv.comp hY)]
  calc
    _ = (Measure.map Y (μ.withDensity J)).withDensity V := by
      ext1 s hs
      rw [Measure.map_apply hY hs,withDensity_apply _ (hY hs),withDensity_apply _ hs,
        setLIntegral_map hs hv hY]; rfl
    _ = ((diskArea b).withDensity W).withDensity V := congrArg (fun ν : Measure Plane =>
          ν.withDensity V) h
    _ = diskArea b := withDensity_inv_same hw
      (Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (n.pos y)).ne')
      (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)

theorem polar_jacobi (polar : OpticalPolarArea) : PolarJacobiFormula := by
  intro n b hb hd hn x hx e Z d j hz ht hm hY hj hfield
  have ho : MeasurableSet (openTimes d) :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hm.comp measurable_fst))
  have he : rayVolume.restrict (raysTo d) = rayVolume.restrict (openTimes d) := by
    apply fibre_restrict circle (domain_measurable hm) ho
    intro θ
    change Ioc (0:ℝ) (d θ) =ᵐ[volume] Ioo 0 (d θ)
    exact Ioc_ae_eq_Icc.trans Ioo_ae_eq_Icc.symm
  rw [he]
  exact undo_density (n := n) hY hj (polar n b hb hd hn x hx e Z d j hz ht hm hY hj
    (fun θ t h => hfield θ t ⟨h.1,h.2.le⟩))

/-- The classical inverse Santaló chart takes a phase point to its
incoming boundary state and its elapsed optical time. -/
def InverseSantalo : Prop :=
  ∀ (n : Medium) (b : ℝ), 1 < b → SimpleDisc n b → ContDiff ℝ 4 n.n →
    ∀ (u : Rays) (τ : ExitTimes) (Q : Entry) (P : Center),
    (∀ q ∈ incomingWindow b, incomingPath n b q (u n q,τ n q)) →
    (∀ x : Plane, ‖x‖ < b → ∀ θ : ℝ, Q x θ ∈ incomingWindow b ∧
      P x θ ∈ Ioo 0 (τ n (Q x θ)) ∧ u n (Q x θ) (P x θ) = (x,opticalV n x θ)) →
    MeasurableSet (openTimes (τ n)) →
    Measurable (Function.uncurry Q) → Measurable (Function.uncurry P) →
    Measure.map (fun z : Plane × ℝ => (Q z.1 z.2,P z.1 z.2)) (opticalVolume n b) =
      ((incomingMeasure b).prod volume).restrict (openTimes (τ n))

theorem santalo_identity (law : InverseSantalo) : SantaloIdentity := by
  intro n b hb hd hn u τ Q P hu he hdom hf hQ hP
  have ho := open_flight_measurable hdom
  have hr : ((incomingMeasure b).prod volume).restrict (flightDomain n τ) =
      ((incomingMeasure b).prod volume).restrict (openTimes (τ n)) := by
    apply fibre_restrict _ hdom ho
    intro q
    change Icc (0:ℝ) (τ n q) =ᵐ[volume] Ioo 0 (τ n q)
    exact Ioo_ae_eq_Icc.symm
  have hm : Measurable (fun z : Plane × ℝ => (Q z.1 z.2,P z.1 z.2)) :=
    hQ.prodMk hP
  rw [hr,← law n b hb hd hn u τ Q P hu he ho hQ hP,Measure.map_map hf hm]
  apply Measure.map_congr
  have hi : ∀ᵐ x ∂diskArea b, x ∈ ball (0:Plane) b := ae_restrict_mem measurableSet_ball
  have hx : ∀ᵐ z ∂phaseMeasure b, z.1 ∈ ball (0:Plane) b :=
    Measure.quasiMeasurePreserving_fst.ae hi
  have hac : opticalVolume n b ≪ phaseMeasure b :=
    withDensity_absolutelyContinuous (phaseMeasure b) (opticalDensity n)
  have hy : ∀ᵐ z ∂opticalVolume n b, z.1 ∈ ball (0:Plane) b := hac.ae_le hx
  filter_upwards [hy] with z hz
  change (Q z.1 z.2,(u n (Q z.1 z.2) (P z.1 z.2)).1) = (Q z.1 z.2,z.1)
  rw [(he z.1 (mem_ball_zero_iff.mp hz) z.2).2.2]

#print axioms polar_jacobi
#print axioms santalo_identity
end Helmholtz.Simple.Upper.Incoming.Boundary.MeasureB8
end
