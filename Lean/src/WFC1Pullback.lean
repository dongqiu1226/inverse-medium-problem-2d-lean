import WFC1Profiles
import WFC1Zone
import Helmholtz.SpectralRates

/-! TeX 2431–2475. The pullback to patch zero recovers the identical
unsigned cosine ripple, even after a transverse reflection. L² fields
are extended by zero on the plane, prior to the changes of variables. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

theorem move_re (j : ℕ) (L : ℝ) (z : ℂ) :
    ((move L)^[j] z).re = z.re + j*L := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',move,Complex.add_re,Complex.conj_re,Complex.ofReal_re,ih]
    push_cast
    ring

theorem move_im (j : ℕ) (L : ℝ) (z : ℂ) :
    ((move L)^[j] z).im = (-1:ℝ)^j*z.im := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',move,Complex.add_im,Complex.conj_im,Complex.ofReal_im,ih,pow_succ]
    ring

theorem ripple_cos (j : ℕ) (L N : ℝ) (z : ℂ) :
    Real.cos (N*((move L)^[j] z).im) = Real.cos (N*z.im) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',move,Complex.add_im,Complex.conj_im,Complex.ofReal_im,
      add_zero,mul_neg,Real.cos_neg,ih]

theorem patch_pull (R j : ℕ) (W : ℝ) (z : ℂ) :
    lensPatch R W j (chart.symm ((move (spacing R))^[j] z)) =
    lensPatch R W 0 (chart.symm z) := by
  have cr (x : ℂ) : chart.symm x 0 = x.re := rfl
  have ci (x : ℂ) : chart.symm x 1 = x.im := rfl
  have he : (-1:ℝ)^j * (-1)^j = 1 := by rw [← mul_pow];simp
  simp only [lensPatch,cr,ci,move_re,move_im,add_sub_cancel_right,← mul_assoc,he,
    Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul]

theorem extend_wave (u : Waves area) (P : Model ℂ) (N : ℝ) :
    (zeroExtend (waveOp area coordinates P N u) : ℂ → ℂ) =ᵐ[volume]
      fun z => (P.Q N z : ℂ) * extendDisk u z := by
  let v := waveOp area coordinates P N u
  have h : ∀ᵐ z ∂Measure.map coordinates area,
      extendDisk v z = (P.Q N z : ℂ)*extendDisk u z := by
    rw [coord_embed.measurableEmbedding.ae_map_iff]
    filter_upwards [pointwise_ae area (waveValue coordinates P N) u] with z hz
    rw [extend_at,extend_at]
    exact hz
  rw [coord_area,ae_restrict_iff' measurableSet_closedBall] at h
  filter_upwards [h,MemLp.coeFn_toLp (extend_L2 v)] with z hz hh
  change zeroExtend v z = _
  rw [show zeroExtend v z = extendDisk v z from hh]
  by_cases hs : z ∈ Metric.closedBall (0:ℂ) 4
  · exact hz hs
  · simp [extendDisk,hs]

theorem source_ae (u : Waves area) (P : Model ℂ) (j : ℕ) (L N : ℝ) :
    (localSource L j (waveOp area coordinates P N u) : ℂ → ℂ) =ᵐ[volume]
      fun z => (P.Q N ((move L)^[j] z) : ℂ) * extendDisk u ((move L)^[j] z) := by
  have h := extend_wave u P N
  have h' : (zeroExtend (waveOp area coordinates P N u) : ℂ → ℂ)
      =ᵐ[Measure.map (move L)^[j] volume] fun z => (P.Q N z : ℂ) * extendDisk u z := by
    rw [((move_area L).iterate j).map_eq];exact h
  exact (Lp.coeFn_compMeasurePreserving _ ((move_area L).iterate j)).trans
    (ae_of_ae_map ((move_area L).iterate j).measurable.aemeasurable h')

variable (R : ℕ) (W : ℝ) (M : Model ℂ) (hw : 0 < W) (hc : M.χ = signedCopies R W ∘ chart.symm)

def rippleAt (N : ℝ) (z : ℂ) := lensPatch R W 0 (chart.symm z) * Real.cos (N*z.im)

theorem same_ripple (hl : ∀ z, M.ℓ z = z.im) (N : ℝ) {j : ℕ} (hj : j < 2^R) (z : ℂ) :
    (pieces R W chart M hw hc j).Q N ((move (spacing R))^[j] z) =
      (Patch.sgn R j:ℝ) * rippleAt R W N z := by
  change signedPatch R W chart j _ * Real.cos (N * M.ℓ _) = _
  rw [signedPatch,if_pos hj,hl,ripple_cos,patch_pull,mul_assoc]
  rfl

theorem unsigned_source (hl : ∀ z, M.ℓ z = z.im) (N : ℝ) {j : ℕ} (hj : j < 2^R)
    (u : Waves area) :
    (incoming R (spacing R) (fun i => waveOp area coordinates (pieces R W chart M hw hc i) N)
      u j : ℂ → ℂ) =ᵐ[volume]
      fun z => (rippleAt R W N z : ℂ) * extendDisk u ((move (spacing R))^[j] z) := by
  let P := pieces R W chart M hw hc j
  let g := localSource (spacing R) j (waveOp area coordinates P N u)
  filter_upwards [source_ae u P j (spacing R) N,Lp.coeFn_smul (Patch.sgn R j) g] with z hz hs
  change (Patch.sgn R j • g : GlobalWave) z = _
  refine hs.trans ?_
  change Patch.sgn R j • g z = _
  rw [show g z = _ from hz]
  unfold P
  rw [same_ripple R W M hw hc hl N hj]
  rcases Patch.sign_unit R j hj with h|h <;> simp [h]


theorem patch_mem (P : Model ℂ) :
    MemLp (fun z => (P.χ z : ℂ)) 2 volume :=
  (Complex.continuous_ofReal.comp P.sc.continuous).memLp_of_hasCompactSupport
    (P.cc.comp_left Complex.ofReal_zero)

def majorant (P : Model ℂ) : GlobalWave := (patch_mem P).toLp _

theorem adjacent_estimate (hl : ∀ z, M.ℓ z = z.im) (N : ℝ) {j : ℕ} (hj : j+1 < 2^R)
    (u : Waves area) (α : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), lensPatch R W 0 (chart.symm z) ≠ 0 →
      ‖extendDisk u ((move (spacing R))^[j+1] z) -
        α * extendDisk u ((move (spacing R))^[j] z)‖ ≤ ε) :
    let P := pieces R W chart M hw hc
    let X := incoming R (spacing R) (fun i => waveOp area coordinates (P i) N) u
    ‖X (j+1) - α • X j‖ ≤ ε * ‖majorant (P 0)‖ := by
  let P := pieces R W chart M hw hc
  let X := incoming R (spacing R) (fun i => waveOp area coordinates (P i) N) u
  have hp : 0 < (2:ℕ)^R := pow_pos (by decide) _
  have ha : Patch.sgn R 0 = 1 := by rw [Patch.sgn,first_sign];rfl
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (X (j+1)) (α • X j),Lp.coeFn_smul α (X j),
    unsigned_source R W M hw hc hl N hj u,
    unsigned_source R W M hw hc hl N (show j < 2^R by omega) u,
    MemLp.coeFn_toLp (patch_mem (P 0)),h] with z h₁ h₂ h₃ h₄ h₅ hz
  change ‖(X (j+1) - α • X j : GlobalWave) z‖ ≤ ε * ‖majorant (P 0) z‖
  have hx : majorant (P 0) z = (lensPatch R W 0 (chart.symm z) : ℂ) := by
    change majorant (P 0) z = (lensPatch R W 0 (chart.symm z) : ℂ)
    refine h₅.trans ?_
    change (signedPatch R W chart 0 z : ℂ) = _
    rw [signedPatch,if_pos hp,ha,Int.cast_one,one_mul]
  rw [hx,h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul]
  unfold X
  rw [h₃,h₄,mul_left_comm α,← mul_sub,norm_mul,Complex.norm_real,Complex.norm_real,
    rippleAt,norm_mul]
  by_cases he : lensPatch R W 0 (chart.symm z) = 0
  · simp [he]
  rw [mul_assoc,mul_comm ε]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _)
      (by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _)).trans (hz he)) (norm_nonneg _)

#print axioms patch_mem
#print axioms adjacent_estimate
#print axioms move_re
#print axioms move_im
#print axioms ripple_cos
#print axioms patch_pull
#print axioms extend_wave
#print axioms source_ae
#print axioms same_ripple
#print axioms unsigned_source
end Helmholtz.Instability.P1HS.Cone.WFC1

