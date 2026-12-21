import HourEApprox

/-! The clipped energy is integrated on precisely the chords meeting
the half disk. A direct comparison proves the estimate for the norm
of the physical point-source difference over the entire torus. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand Helmholtz.Simple.OpticalComparison
open Helmholtz.Paper.WKB (traceCost)
open Helmholtz.Concentration.P1S5Geometry (arcDistance arc_integrable observedMeasure
  observedChords)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Optimality.AngularParity.Disk.Wide (endpointE_eq)
open Helmholtz.P1S5Flow (smallClass twoSize)
open Helmholtz.P1S5Flow.Perturb (sizeE jacobiCostE inverseRootE inverseRootE_compare
  outsideE smallE_bounds)
open MeasureTheory Filter Set Metric
open scoped Real
set_option maxHeartbeats 2900000

variable {s : Survey} {v : VolumeSettings s} {o : Observation} {n m : Medium}
  {k M β ε : ℝ} {l : ℕ} {common : Signal}

theorem gapE_integral {s : Survey} (hk : 0 < k)
    (hu : n ∈ smallClass l β ε) (hw : m ∈ smallClass l β ε)
    (hl : 2 ≤ l) (he : jacobiCostE s.b*ε ≤ 1/8) :
    Integrable (fun z => gapE s n m k z^2) (endpoints (period s.b)) ∧
    (∫ z, gapE s n m k z^2 ∂endpoints (period s.b)) =
      clippedEnergy (observedMeasure s.b) (arcDistance s.b) n m k := by
  have hb := (s.hd.trans s.hb).le
  have hb' := zero_lt_one.trans_le hb
  rw [endpointE_eq]
  refine ⟨arc_integrable hb' n m hk.le,?_⟩
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hh (a : Medium) (ha : a ∈ smallClass l β ε) :
      arcDistance s.b a z = Helmholtz.P1S5Flow.Perturb.chordLengthE s.b z := by
    obtain ⟨hc,hε,hf⟩ := sizeE ha hl
    have hJ : 0 ≤ jacobiCostE s.b := by unfold jacobiCostE; positivity
    obtain ⟨_,hm,hM⟩ := smallE_bounds hb hc.sign ((mul_le_mul_of_nonneg_left hε hJ).trans he)
    exact outsideE hc hf hb' hm hM hz
  simp [gapE,clipped,hh n hu,hh m hw]

theorem fourE_sq {x y z w a : ℝ} (ha : 0 ≤ a) (h : a ≤ x + y + z + w) :
    a^2 ≤ 4*(x^2+y^2+z^2+w^2) := by
  nlinarith only [pow_le_pow_left₀ ha h 2,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x-w),
    sq_nonneg (y-z),sq_nonneg (y-w),sq_nonneg (z-w)]

theorem integratedE_sq {L P Q D : ℝ} {R T W : Signal} {f : Pair → ℝ}
    (hL : 0 ≤ L)
    (hR : Integrable (sigSq R) (endpoints L)) (hR' : (∫ z, sigSq R z ∂endpoints L) ≤ D^2)
    (hT : Integrable (sigSq T) (endpoints L)) (hT' : (∫ z, sigSq T z ∂endpoints L) ≤ D^2)
    (hf : Integrable (fun z => f z^2) (endpoints L))
    (h : ∀ z : Pair, ‖W z.1 z.2‖ ≤ ‖R z.1 z.2‖ + ‖T z.1 z.2‖ + P + Q*f z) :
    (∫ z, sigSq W z ∂endpoints L) ≤
      4*(D^2+D^2+L^2*P^2 + Q^2*(∫ z, f z^2 ∂endpoints L)) := by
  by_cases hi : Integrable (sigSq W) (endpoints L)
  · obtain ⟨hP,hP'⟩ := area_const hL (P^2)
    have hj := (((hR.add hT).add hP).add (hf.const_mul (Q^2))).const_mul (4:ℝ)
    refine (integral_mono hi hj ?_).trans ?_
    · intro z
      simp only [Pi.add_apply,sigSq]
      simpa only [mul_pow] using fourE_sq (norm_nonneg _) (h z)
    rw [integral_const_mul,integral_add' ((hR.add hT).add hP) (hf.const_mul (Q^2)),
      integral_add' (hR.add hT) hP,integral_add' hR hT,hP',integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (add_le_add hR' hT') le_rfl) le_rfl) (by norm_num)
  rw [integral_undef hi]
  have hi' : 0 ≤ ∫ z, f z^2 ∂endpoints L := integral_nonneg fun _ => sq_nonneg _
  positivity

def opticalE_sq {s : Survey} (v : VolumeSettings s) (o : Observation) :=
  let L := period s.b
  let H := traceCost s.b v.P v.A v.D
  4*(H^2+H^2 + L^2*(2*(ampE s o+|o.B|))^2 + (2*inverseRootE o.ρ)^2)

theorem opticalE_sq_nn (v : VolumeSettings s) (o : Observation) :
    0 ≤ opticalE_sq v o := by unfold opticalE_sq; dsimp only; positivity

theorem collectE {L A B C D X M r : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ X) (hm : 0 ≤ M) (hr : 0 ≤ r) :
    4*((D*r)^2+(D*r)^2+L^2*(2*(A*M+B*r))^2+C^2*X) ≤
      4*(D^2+D^2+L^2*(2*(A+B))^2+C^2)*(Real.sqrt X+M+r)^2 := by
  let Z := Real.sqrt X+M+r
  have h₁ : r ≤ Z := by unfold Z; linarith [Real.sqrt_nonneg X]
  have h₂ : M ≤ Z := by unfold Z; linarith [Real.sqrt_nonneg X]
  have h₃ : X ≤ Z^2 := (Real.sq_sqrt hx).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by unfold Z; linarith) 2)
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h₁ 2) (sq_nonneg D)
  have h₄ : 2*(A*M+B*r) ≤ 2*(A+B)*Z := by
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₂ ha)
      (mul_le_mul_of_nonneg_left h₁ hb)) (by norm_num)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₄ 2) (sq_nonneg L)
  rw [mul_pow D]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hd hd) hq)
    (mul_le_mul_of_nonneg_left h₃ (sq_nonneg C))) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold Z
  ring

theorem pointEnergyE (hn : BoundarySettingsE.Expansion v o n k common)
    (hm : BoundarySettingsE.Expansion v o m k common)
    (hk : 0 < k) (hu : n ∈ smallClass l β ε) (hw : m ∈ smallClass l β ε)
    (hl : 2 ≤ l) (he : jacobiCostE s.b*ε ≤ 1/8) :
    measureCost (period s.b) (nearObservation o.green n s.b k) (nearObservation o.green m s.b k) ≤
      opticalE_sq v o * (Real.sqrt (clippedEnergy (observedMeasure s.b) (arcDistance s.b) n m k) +
        max (twoSize n) (twoSize m) + k⁻¹)^2 := by
  obtain ⟨R,T,hR,hR',hT,hT',hp⟩ := approxE_pair hn hm hk hu hw hl he
  obtain ⟨hf,hf'⟩ := gapE_integral hk hu hw hl he
  have hb := zero_lt_one.trans (s.hd.trans s.hb)
  have hL : 0 ≤ period s.b := by unfold period; positivity
  have hM := (sizeE hu hl).1.sign.trans (le_max_left _ (twoSize m))
  have hX : 0 ≤ ∫ z, gapE s n m k z^2 ∂endpoints (period s.b) :=
    integral_nonneg fun _ => sq_nonneg _
  unfold measureCost
  rw [← hf']
  refine (integratedE_sq hL hR hR' hT hT' hf hp).trans ?_
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact collectE (ampE_nonneg s o) (abs_nonneg _) hX hM (inv_nonneg.mpr hk.le)

end Helmholtz.Simple.Upper
end
