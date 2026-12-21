import FinishB1Set

/-! Lemma 5.2 stated for the same pointwise remainder on the closed
observation pairs. The L² integral on B₁×Σ uses the product measure.
The witness for square integrability avoids a convention about the
value of an integral of a nonintegrable function. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Paper.Stationary (Probe interior observation_disk_finite
  observation_edge_finite Optics)
open Helmholtz.Paper.WKB (wkb_value)
open Incoming.Boundary (Collar reference)
open Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Defect (pole pole_norm)
open Defect.Cone MeasureTheory Set Filter Metric
open scoped Topology Real
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {γ : ℝ}
  {d : Collar hs γ} {o : Observation} {n : Medium} {C B k : ℝ}

def exactProfile (s : Survey) (n : Medium) (k : ℝ) : Probe :=
  fun x t => wkb k ((s.model n).travel x t) ((s.model n).base x t)
    ((s.model n).correction x t)

def exactRemainder (s : Survey) (o : Observation) (n : Medium) (k : ℝ) : Probe :=
  fun x t => (Real.sqrt k:ℂ)*o.green n k x (pole s t) - exactProfile s n k x t

def ActualRemainder (d : Collar hs γ) (o : Observation) (C B : ℝ) (n : Medium) (k : ℝ) :=
  let s := reference d
  let R := exactRemainder s o n k
  let μ := (interior 1).prod (perimeter s)
  (∀ x t, ObservationPair d x t →
    (Real.sqrt k:ℂ)*o.green n k x (pole s t) =
      wkb k ((s.model n).travel x t) ((s.model n).base x t)
        ((s.model n).correction x t) + R x t) ∧
  remBound (period s.b) k C (separated s.b (4*(layout d).r))
    (fun u t => R (pole s u) t) ∧
  Integrable (fun z : Plane × ℝ => ‖R z.1 z.2‖^2) μ ∧
  (∫ z : Plane × ℝ, ‖R z.1 z.2‖^2 ∂μ) ≤ (C*k⁻¹*Real.sqrt (k⁻¹))^2 ∧
  ∀ x ∈ ball (0:Plane) 1, ∀ t : ℝ,
    ‖(Real.sqrt k:ℂ)*o.green n k x (pole s t)‖ ≤ B

private def projectDisk (x : Plane) := (max 1 ‖x‖)⁻¹ • x

private theorem projectDisk_le (x : Plane) : ‖projectDisk x‖ ≤ 1 := by
  have h : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [projectDisk,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  exact (inv_mul_le_iff₀ h).mpr (by rw [mul_one]; exact le_max_right _ _)

theorem RealCoefficients.continuous_profile (h : RealCoefficients d)
    (hn : n ∈ S) (hk : 1 ≤ k) :
    let s := reference d
    ∃ W : Probe, Continuous (Function.uncurry W) ∧ Columns.finite W ∧
      ∀ x ∈ closedBall (0:Plane) 1, ∀ t, W x t = exactProfile s n k x t := by
  let s := reference d
  let g := layout d
  let i : S := ⟨n,hn⟩
  let z : Plane × ℝ → Joint := fun p => (pole s p.2,projectDisk p.1)
  have hd : Continuous projectDisk :=
    ((continuous_const.max continuous_norm).inv₀ (fun x =>
      (zero_lt_one.trans_le (le_max_left 1 ‖x‖)).ne')).smul continuous_id
  have hz : Continuous z := ((boundary_continuous s.b).comp continuous_snd).prodMk
    (hd.comp continuous_fst)
  have hZ (p : Plane × ℝ) : z p ∈ ball (0:Joint) g.R :=
    pair_ball ((pole_norm s _).trans_lt (Recorded.size g))
      ((projectDisk_le _).trans_lt ((s.hd.trans s.hb).trans (Recorded.size g)))
  have hc {m : ℕ} {f : ↥S → Joint → ℝ} (hf : Jets m 0 (ball 0 g.R) f) :
      Continuous (fun p => f i (z p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hf.regular i _ (hZ p)).continuousAt.comp hz.continuousAt
  obtain ⟨φ,a,b,_,_,hφ,ha,hb,he⟩ := h
  let W : Probe := fun x t => wkb k (φ i (z (x,t))) (a i (z (x,t))) (b i (z (x,t)))
  have hw : Continuous (Function.uncurry W) := by
    have h₁ := hc hφ
    have h₂ := hc ha
    have h₃ := hc hb
    change Continuous (fun p => wkb k (φ i (z p)) (a i (z p)) (b i (z p)))
    unfold wkb PhaseLift.wave
    have hwave := (Complex.continuous_ofReal.comp
      ((continuous_const (y:=k) |>.mul h₁).add (continuous_const (y:=π/4))))
    exact (hwave.mul continuous_const).cexp.mul ((Complex.continuous_ofReal.comp h₂).add
      ((Complex.continuous_ofReal.comp h₃).div_const _))
  obtain ⟨P,_,hp⟩ := ha.step.1
  obtain ⟨Q,_,hq⟩ := hb.step.1
  refine ⟨W,hw,⟨P+Q,hw.measurable,?_⟩,?_⟩
  · intro x t
    exact wkb_value hk (by simpa using hp i _ (hZ (x,t))) (by simpa using hq i _ (hZ (x,t)))
  intro x hx t
  have hx' := mem_closedBall_zero_iff.mp hx
  have hz' : z (x,t) = (pole s t,x) := by simp [z,projectDisk,max_eq_left hx']
  obtain ⟨h₁,_,h₂,h₃,_⟩ := he i x t (.inl hx')
  unfold W
  rw [hz',h₁,h₂,h₃] <;> rfl

theorem Remainders.actual (h : Remainders d o C B n k) (hr : RealCoefficients d)
    (hn : n ∈ S) (hk : 1 ≤ k) : ActualRemainder d o C B n k := by
  let s := reference d
  let μ := (interior 1).prod (perimeter s)
  letI : IsFiniteMeasure (perimeter s) := observation_edge_finite _
  letI := observation_disk_finite 1
  let R := exactRemainder s o n k
  obtain ⟨W,_,hW,he⟩ := hr.continuous_profile hn hk
  let F := bulk s o n k - W
  let U := bulk s o n k - corrected s n k
  have hF : Columns.finite F := (show Columns.finite (bulk s o n k) from ⟨_,h.1⟩).diff hW
  obtain ⟨A,hA⟩ := hF
  have hf : MemLp (Function.uncurry F) 2 μ := Columns.bounded_L2 hA.1 (fun p => hA.2 _ _)
  have hi := (memLp_two_iff_integrable_sq_norm hA.1.aestronglyMeasurable).mp hf
  have h₀ : ∀ᵐ x ∂interior 1, x ∈ ball (0:Plane) 1 := ae_restrict_mem measurableSet_ball
  have h₁ : (fun z : Plane × ℝ => ‖F z.1 z.2‖^2) =ᵐ[μ] fun z => ‖R z.1 z.2‖^2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀] with z hz
    simp only [F,Pi.sub_apply,bulk,if_pos hz,he _ (ball_subset_closedBall hz),R,exactRemainder,pole] <;> rfl
  have hm := hi.congr h₁
  have h₂ : (∫ z : Plane × ℝ, ‖R z.1 z.2‖^2 ∂μ) =
      Columns.hs (interior 1) (perimeter s) U ^ 2 := by
    rw [Columns.hs_sq,integral_prod_symm _ hm]
    apply integral_congr_ae
    filter_upwards with t
    apply integral_congr_ae
    filter_upwards [h₀] with x hx
    simp only [U,Pi.sub_apply,bulk,if_pos hx,corrected,Optics.field,
      if_pos (ball_subset_ball s.hd.le hx),Optics.amplitude,Optics.next,Bool.false_eq_true,
      if_false,R,exactRemainder,exactProfile,pole]
  refine ⟨?_,h.2.2,hm,h₂.trans_le (pow_le_pow_left₀ (Columns.hs_nn _ _ _) h.2.1 2),?_⟩
  · intro x t _
    change _ = exactProfile s n k x t + (_ - exactProfile s n k x t)
    abel
  intro x hx t
  have hb := h.1.2 x t
  rw [bulk,if_pos hx] at hb
  exact hb

#print axioms RealCoefficients.continuous_profile
#print axioms Remainders.actual
end Helmholtz.Simple.Upper.Uniform
end
