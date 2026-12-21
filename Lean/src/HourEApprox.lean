import HourEBoundary
import CloseOptical

/-! Replace the principal amplitudes by the same Euclidean amplitude
on both sides. The resulting phase term is a clipped travel-time
difference. Only the true Green correction contributes on short chords. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand Helmholtz.Simple.OpticalComparison
open Helmholtz.Paper.WKB (traceCost)
open Helmholtz.Concentration.P1S5Geometry (arcDistance phase_pair)
open Helmholtz.P1S5Flow (smallClass twoSize)
open Helmholtz.P1S5Flow.Perturb (sizeE jacobiCostE inverseRootE inverseRootE_compare
  amplitudeE_relative chordLengthE)
open MeasureTheory Filter Set Metric
open scoped Real
set_option maxHeartbeats 2200000

variable {s : Survey} {v : VolumeSettings s} {o : Observation} {n m : Medium}
  {k M β ε : ℝ} {l : ℕ} {common : Signal}

def flatE (s : Survey) (o : Observation) (z : Pair) :=
  if o.ρ ≤ chordLengthE s.b z then inverseRootE (chordLengthE s.b z) else 0

def ampE (s : Survey) (o : Observation) := inverseRootE o.ρ * (6*jacobiCostE s.b)

def gapE (s : Survey) (n m : Medium) (k : ℝ) (z : Pair) :=
  clipped k (arcDistance s.b n z - arcDistance s.b m z)

def modelE (s : Survey) (o : Observation) (n : Medium) (k : ℝ) (z : Pair) :=
  leading k (times s n z.1 z.2) (flatE s o z)

theorem flatE_bound (s : Survey) (o : Observation) (z : Pair) :
    |flatE s o z| ≤ inverseRootE o.ρ := by
  unfold flatE
  split
  · rename_i h
    obtain ⟨ha,hb⟩ := inverseRootE_compare o.hρ h
    rwa [abs_of_nonneg ha]
  · rw [abs_zero]
    exact (inverseRootE_compare o.hρ le_rfl).1

theorem ampE_nonneg (s : Survey) (o : Observation) : 0 ≤ ampE s o := by
  have h := (inverseRootE_compare o.hρ le_rfl).1
  unfold ampE jacobiCostE
  positivity

theorem leadingE_sub (k t a b : ℝ) : ‖leading k t a - leading k t b‖ = |a-b| := by
  rw [leading,leading,← mul_sub,← Complex.ofReal_sub,norm_mul,wave_norm,one_mul,
    Complex.norm_real,Real.norm_eq_abs]

theorem modelE_gap (s : Survey) (o : Observation) (n m : Medium)
    (hk : 0 < k) (z : Pair) :
    ‖modelE s o n k z - modelE s o m k z‖ ≤ 2*inverseRootE o.ρ * gapE s n m k z := by
  let a := (flatE s o z:ℂ)*PhaseLift.wave (π/4)
  have he (u : Medium) : modelE s o u k z = a * PhaseLift.wave (k * arcDistance s.b u z) := by
    rw [modelE,leading,timesE_eq,wave_add]
    unfold a
    ring
  have ha : ‖a‖ ≤ inverseRootE o.ρ := by
    rw [show a = (flatE s o z:ℂ)*PhaseLift.wave (π/4) from rfl,norm_mul,wave_norm,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact flatE_bound s o z
  rw [he,he]
  refine (phase_pair hk _ _ a a).trans ?_
  rw [sub_self,norm_zero,zero_add]
  have hg : 0 ≤ gapE s n m k z := le_min zero_le_one (mul_nonneg hk.le (abs_nonneg _))
  change ‖a‖ * (2 * gapE s n m k z) ≤ _
  exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 2 * gapE s n m k z)).trans_eq
    (by ring)

theorem BoundarySettingsE.Expansion.approx (h : BoundarySettingsE.Expansion v o n k common)
    (hk : 0 < k) (hn : n ∈ smallClass l β ε) (hl : 2 ≤ l)
    (he : jacobiCostE s.b*ε ≤ 1/8) (hM : twoSize n ≤ M) :
    ∃ R : Signal, Integrable (sigSq R) (endpoints (period s.b)) ∧
      (∫ z, sigSq R z ∂endpoints (period s.b)) ≤ (traceCost s.b v.P v.A v.D/k)^2 ∧
      ∀ z : Pair, ‖(nearObservation o.green n s.b k z.1 z.2 - common z.1 z.2) -
        modelE s o n k z‖ ≤ ‖R z.1 z.2‖ + (ampE s o*M + |o.B|/k) := by
  obtain ⟨_,a,b,R,hj,h₀,h₁,hi,hr⟩ := h
  obtain ⟨hcl,he',_⟩ := sizeE hn hl
  have hM' := hcl.sign.trans hM
  have hJ : 0 ≤ jacobiCostE s.b := by unfold jacobiCostE; positivity
  refine ⟨R,hi,hr,?_⟩
  intro z
  have ha : |a z.1 z.2-flatE s o z| ≤ ampE s o*M := by
    by_cases hz : z ∈ separated s.b o.ρ
    · have hd := (separatedE_eq s o z).mp hz
      rw [flatE,if_pos hd]
      have hA := amplitudeE_relative hcl (s.hd.trans s.hb).le
        ((mul_le_mul_of_nonneg_left he' hJ).trans he) o.hρ hd (hj z hz).2
      exact hA.trans ((show inverseRootE o.ρ * (6 * (jacobiCostE s.b * twoSize n)) =
        ampE s o * twoSize n by unfold ampE; ring).trans_le
        (mul_le_mul_of_nonneg_left hM (ampE_nonneg s o)))
    · rw [h₀ z hz,flatE,if_neg (mt (separatedE_eq s o z).mpr hz),sub_self,abs_zero]
      exact mul_nonneg (ampE_nonneg s o) hM'
  obtain ⟨hb,hw⟩ := h₁ z
  let t := times s n z.1 z.2
  let w := wkb k t (a z.1 z.2) (b z.1 z.2)
  let A := leading k t (a z.1 z.2)
  have hW : ‖w-A‖ ≤ |o.B|/k := (correction_size hk _ _ _).trans_le
    (div_le_div_of_nonneg_right (hb.trans (le_abs_self _)) hk.le)
  have hA : ‖A-modelE s o n k z‖ ≤ ampE s o*M := (leadingE_sub _ _ _ _).trans_le ha
  rw [hw]
  change ‖w + R z.1 z.2 - modelE s o n k z‖ ≤ _
  have h₂ := dist_triangle (w + R z.1 z.2) w (modelE s o n k z)
  have h₃ := dist_triangle w A (modelE s o n k z)
  simp only [dist_eq_norm,add_sub_cancel_left] at h₂ h₃
  linarith

theorem approxE_pair (hn : BoundarySettingsE.Expansion v o n k common)
    (hm : BoundarySettingsE.Expansion v o m k common)
    (hk : 0 < k) (hu : n ∈ smallClass l β ε) (hw : m ∈ smallClass l β ε)
    (hl : 2 ≤ l) (he : jacobiCostE s.b*ε ≤ 1/8) :
    let U := nearObservation o.green n s.b k
    let V := nearObservation o.green m s.b k
    let M := max (twoSize n) (twoSize m)
    let μ := endpoints (period s.b)
    let D := (traceCost s.b v.P v.A v.D/k)^2
    ∃ R T : Signal, Integrable (sigSq R) μ ∧ (∫ z, sigSq R z ∂μ) ≤ D ∧
      Integrable (sigSq T) μ ∧ (∫ z, sigSq T z ∂μ) ≤ D ∧
      ∀ z : Pair, ‖(U-V) z.1 z.2‖ ≤ ‖R z.1 z.2‖ + ‖T z.1 z.2‖ +
        2*(ampE s o*M+|o.B|/k) + 2*inverseRootE o.ρ * gapE s n m k z := by
  obtain ⟨R,hR,hR',h₁⟩ := hn.approx hk hu hl he (le_max_left _ (twoSize m))
  obtain ⟨T,hT,hT',h₂⟩ := hm.approx hk hw hl he (le_max_right (twoSize n) _)
  refine ⟨R,T,hR,hR',hT,hT',?_⟩
  intro z
  let u := nearObservation o.green n s.b k z.1 z.2 - common z.1 z.2
  let w := nearObservation o.green m s.b k z.1 z.2 - common z.1 z.2
  have hd : ‖u-w‖ ≤ ‖u-modelE s o n k z‖ + ‖modelE s o n k z-modelE s o m k z‖ +
      ‖w-modelE s o m k z‖ := by
    have h₃ := dist_triangle u (modelE s o n k z) w
    have h₄ := dist_triangle (modelE s o n k z) (modelE s o m k z) w
    rw [dist_comm (modelE s o m k z) w] at h₄
    simp only [dist_eq_norm] at h₃ h₄
    linarith
  dsimp only [Pi.sub_apply]
  have h₃ := hd.trans (add_le_add (add_le_add (h₁ z) (modelE_gap s o n m hk z)) (h₂ z))
  simp only [u,w,sub_sub_sub_cancel_right] at h₃
  exact h₃.trans_eq (by ring)

end Helmholtz.Simple.Upper
end
