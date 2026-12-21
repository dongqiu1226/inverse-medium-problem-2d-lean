import NextB2Rows

/-! The differentiated Santaló identity. The division by the
index below is essential since the flight variable is optical time. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open MeasureTheory Filter Set Metric
open scoped Real ENNReal
set_option maxHeartbeats 2500000

variable {s : Survey} {a : Medium} {k : Coefficients} {w : Phase} {A L C : ℝ}

def chordCoeff (s : Survey) (a : Medium) (k : Coefficients) (q : EndsE) (t : ℝ)
    (j : Fin 2) (i : PartE) :=
  cut s (rayE s a q t)*k j i q (rayE s a q t)/a.n (rayE s a q t)

theorem chord_size (hk : ∀ j i, Amplitude (k j i) L)
    {c : ℝ} (hc : 0 < c) (ha : ∀ x, c ≤ a.n x) (s : Survey)
    (q : EndsE) (t : ℝ) (j : Fin 2) (i : PartE) :
    |chordCoeff s a k q t j i| ≤ (∫ z, envelope3 L z)/c := by
  rw [chordCoeff,abs_div,abs_mul,abs_of_nonneg (cut_nonneg _ _),abs_of_pos (a.pos _)]
  exact div_le_div₀ (integral_nonneg (envelope3_nonneg (hk j i).budget))
    ((mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _)).trans ((hk j i).size _ _)) hc (ha _)

def testedRow (s : Survey) (e : EndpointE s A) (k : Coefficients)
    (w : Phase) (f : Fin 2 → Plane → ℝ) (q : EndsE) (x : Plane) :=
  f 0 x*density s e k w 0 q x + f 1 x*density s e k w 1 q x

theorem tested_change (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (e : EndpointE s A)
    (hk : ∀ j i, Amplitude (k j i) L) (hw : firstRegular w) (ht : periodic2 w (period s.b))
    (f : Fin 2 → Plane → ℝ) (hf : ∀ j, Continuous (f j)) :
    (∫ x, f 0 x*(jetField s a e k w 0 x).re) +
    (∫ x, f 1 x*(jetField s a e k w 1 x).re) =
      ∫ q, (∫ t in Ioc 0 (actualExit s.b a q),
        ∑ j : Fin 2, f j (rayE s a q t)*jetPairE w (e.pt q) (chordCoeff s a k q t j))
          ∂incomingMeasure s.b := by
  let F := testedRow s e k w f
  obtain ⟨T,hh⟩ := flight_exists h
  obtain ⟨N,hn,hb⟩ := density_bound e hk hw ht
  letI : IsFiniteMeasure (incomingMeasure s.b) := finite_incoming s.b
  letI : IsFiniteMeasure (diskArea s.b) := finite_area s.b
  have hm : Measurable (Function.uncurry F) :=
    (((hf 0).measurable.comp measurable_snd).mul (density_meas e hk hw 0)).add
      (((hf 1).measurable.comp measurable_snd).mul (density_meas e hk hw 1))
  obtain ⟨hi,he⟩ := hh.change F hm
  let G := fun j (p : Plane × ℝ) => f j p.1*row s a e k w j p.1 p.2
  have hg (j : Fin 2) : Integrable (G j) (phaseMeasure s.b) := by
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Plane) s.b).exists_bound_of_continuousOn
      (hf j).continuousOn
    refine (integrable_const (|M| * N)).mono' (((hf j).measurable.comp measurable_fst).mul
      (row_meas h e hk hw j)).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=diskArea s.b) (ν:=circle)).ae
      (ae_restrict_mem measurableSet_ball)] with p hp
    unfold G
    rw [norm_mul]
    exact mul_le_mul ((hM _ (ball_subset_closedBall hp)).trans (le_abs_self _))
      (hb _ _ _) (norm_nonneg _) (abs_nonneg _)
  have hg' : Integrable (phaseIntegrand (s.entry a) F) (phaseMeasure s.b) :=
    (hg 0).add (hg 1)
  have hs (j : Fin 2) :
      (∫ x, f j x*(jetField s a e k w j x).re) = ∫ p, G j p ∂phaseMeasure s.b := by
    rw [integral_prod _ (hg j)]
    have hx (x : Plane) (hx : x ∉ ball (0:Plane) s.b) :
        (∫ θ, G j (x,θ) ∂circle) = 0 := by
      have hn := (mid_lt s).le.trans (s.hb.le.trans (show s.b ≤ ‖x‖ by simpa [mem_ball] using hx))
      simp [G,row,density,cut_zero hn]
    rw [show (∫ x, ∫ θ, G j (x,θ) ∂circle ∂diskArea s.b) =
      ∫ x, ∫ θ, G j (x,θ) ∂circle from setIntegral_eq_integral_of_forall_compl_eq_zero hx]
    apply integral_congr_ae
    filter_upwards [jet_row h e hk hw ht j] with x hu
    rw [hu,← integral_const_mul]
  rw [hs 0,hs 1,← integral_add (hg 0) (hg 1)]
  refine he.symm.trans ?_
  rw [integral_prod _ (hi.mpr hg')]
  apply integral_congr_ae
  filter_upwards [hh.duration_le] with q hq
  change (∫ t, liftFlight a (actualFlow s.b) (actualExit s.b) (F q) (q,t) ∂timeBand T) = _
  rw [flight_integral q hq (F q),rayIntegral,integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  rw [Fin.sum_univ_two]
  unfold F testedRow density chordCoeff rayE jetPairE
  ring

end Helmholtz.Simple.Upper.HalfOrder
end
