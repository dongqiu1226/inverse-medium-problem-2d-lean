import WFC1Pullback
import WFC1Transport

/-! Lemma 6.2, incidence term. Exact transport of a guided packet in
both cones, followed by a stability estimate for physical L² sources.
We do not assume that guided modes span the outgoing scattering states.
The field approximation below is an outstanding analytic obligation
when applying this calculation to an actual incident wave. -/

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace
open Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.P1Strip.WFC1

def orientedPacket (r : ℕ) (k : ℝ) (rev : Bool) (s : Finset ℕ)
    (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  packet k (frequency r) s a (if rev then -z.re else z.re) z.im

theorem packet_shift (r : ℕ) (k : ℝ) (s : Finset ℕ) (a : ℕ → ℂ) (x y : ℝ) :
    packet k (frequency r) s a (x + spacing r) (-y) =
      clock r k * packet k (frequency r) s a x y := by
  have hc : clock r k = Sphere.halfPhase (frequency r) k :=
    strip_phase k (frequency r)
  rw [hc, ← half_length r]
  unfold packet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [exact_forward k _ (frequency_pos r).ne' m]
  ring

theorem oriented_step (r : ℕ) (k : ℝ) (rev : Bool) (s : Finset ℕ)
    (a : ℕ → ℂ) (j : ℕ) (z : ℂ) :
    orientedPacket r k rev s a (move (spacing r) z) =
      (carrier rev (clock r k) (j+1) / carrier rev (clock r k) j) *
        orientedPacket r k rev s a z := by
  rw [carrier_next (clock_unit r k)]
  cases rev with
  | false =>
    simpa [orientedPacket,move] using packet_shift r k s a z.re z.im
  | true =>
    have hc : clock r k ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [clock_unit]; exact one_ne_zero)
    have h := packet_shift r k s a (-(z.re + spacing r)) (-z.im)
    rw [show -(z.re + spacing r) + spacing r = -z.re by ring,neg_neg] at h
    simp only [orientedPacket,move,Complex.add_re,Complex.conj_re,Complex.ofReal_re,
      Complex.add_im,Complex.conj_im,Complex.ofReal_im,add_zero,if_true]
    rw [h,inv_mul_cancel_left₀ hc]

/-- Identical packet coefficients at the two endpoints of the hop.
The phase is determined by the strip eigenmodes, including reversal.
No division by a possibly vanishing wave value is involved. -/
theorem packet_error (r : ℕ) (k : ℝ) (rev : Bool) (s : Finset ℕ)
    (a : ℕ → ℂ) (j : ℕ) (z v w : ℂ) {δ : ℝ}
    (hv : ‖v - orientedPacket r k rev s a z‖ ≤ δ)
    (hw : ‖w - orientedPacket r k rev s a (move (spacing r) z)‖ ≤ δ) :
    ‖w - (carrier rev (clock r k) (j+1) / carrier rev (clock r k) j) * v‖ ≤ 2 * δ := by
  let q := carrier rev (clock r k) (j+1) / carrier rev (clock r k) j
  let b := orientedPacket r k rev s a z
  have hq : ‖q‖ = 1 := unit_ratio (carrier_unit (clock_unit r k) rev) _ _
  rw [oriented_step r k rev s a j] at hw
  have h := dist_triangle w (q*b) (q*v)
  simp only [dist_eq_norm] at h
  rw [← mul_sub,norm_mul,hq,one_mul,norm_sub_rev b v] at h
  exact h.trans ((add_le_add hw hv).trans_eq (two_mul δ).symm)

variable (r : ℕ) (W : ℝ) (M : Model ℂ) (hw : 0 < W)
    (hc : M.χ = signedCopies r W ∘ chart.symm)

/-- Stable version of the incidence field of LocalEstimates.
The loss is twice the norm of the zeroth patch, independent of N.
The packet may depend on the hop but is fixed across its support. -/
theorem incoming_from_packets (hl : ∀ z, M.ℓ z = z.im) (N k : ℝ)
    (u : Waves area) (rev : Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j, j+1 < 2^r → ∃ (s : Finset ℕ) (a : ℕ → ℂ),
      ∀ᵐ z ∂(volume : Measure ℂ), lensPatch r W 0 (chart.symm z) ≠ 0 →
        ∀ i ∈ ({j,j+1} : Finset ℕ),
          ‖extendDisk u ((move (spacing r))^[i] z) -
            orientedPacket r k rev s a ((move (spacing r))^[i] z)‖ ≤ δ) :
    let P := pieces r W chart M hw hc
    Adjacent (2^r) (carrier rev (clock r k))
      (incoming r (spacing r) (fun i => waveOp area coordinates (P i) N) u)
      (2 * δ * ‖majorant (P 0)‖) := by
  intro P j hj
  obtain ⟨s,a,ha⟩ := h j hj
  apply adjacent_estimate r W M hw hc hl N hj u _ (mul_nonneg (by norm_num) hδ)
  filter_upwards [ha] with z hz
  intro hz₀
  have hv := hz hz₀ j (by simp)
  have hw' := hz hz₀ (j+1) (by simp)
  rw [Function.iterate_succ_apply'] at hw' ⊢
  exact packet_error r k rev s a j _ _ _ hv hw'

end Helmholtz.Instability.P1HS.Cone.WFC1
