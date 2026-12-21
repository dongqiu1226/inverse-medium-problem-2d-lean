import WFA2Parseval
import WaFourier

/-!
Lemma 3.1. Pass from the interval Fourier coefficients to the moments in
WaFourier. The interval has length T and the moments are unnormalised.
The two copies of T in the squared norms leave a single T on the right.
-/
noncomputable section
open MeasureTheory Set
open scoped Topology
open Helmholtz.WaveWindow.Control
namespace Helmholtz.WFA2

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X] {T : ℝ}

theorem moment_eq (ht : 0 < T) (j : ℤ) (u : ℝ → X) :
    moment T j u = T • fourierCoeffOn (neg_lt_zero.mpr ht) u j := by
  have extReal (p q : NormedSpace ℝ X) (h : p.toModule = q.toModule) : p = q := by
    cases p
    cases q
    cases h
    rfl
  have he : (inferInstance : NormedSpace ℝ X) = NormedSpace.restrictScalars ℝ ℂ X :=
    extReal _ _ (Module.ext' _ _ (fun r x => (algebraMap_smul ℂ r x).symm))
  have hs (x : X) : T • x = (T : ℂ) • x := (algebraMap_smul ℂ T x).symm
  rw [hs, fourierCoeffOn_eq_integral, zero_sub, neg_neg, one_div]
  unfold moment
  have hi (f : ℝ → X) : (∫ t in -T..0, f t) =
      @intervalIntegral X _ (NormedSpace.restrictScalars ℝ ℂ X) f (-T) 0 volume :=
    congrArg (fun r => @intervalIntegral X _ r f (-T) 0 volume) he
  rw [hi]
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  change _ = (T : ℂ) • ((T⁻¹ : ℝ) : ℂ) •
    ∫ t in -T..0, fourier (-j) (t : AddCircle T) • u t
  rw [Complex.ofReal_inv, smul_inv_smul₀ (by exact_mod_cast ht.ne' : (T : ℂ) ≠ 0)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [fourier_coe_apply]
  unfold modulation omega
  congr 2
  push_cast
  ring

theorem moment_square [Countable ι] (e : HilbertBasis ι ℂ X) (ht : 0 < T)
    {u : ℝ → X} (hu : Continuous u) :
    HasSum (fun j : ℤ ↦ ‖moment T j u‖^2) (T * ∫ t in -T..0, ‖u t‖^2) := by
  have h := (hilbert_parseval e (neg_lt_zero.mpr ht) hu).mul_left (T^2)
  rw [zero_sub, neg_neg, ← mul_assoc, sq, mul_assoc T T, mul_inv_cancel₀ ht.ne',
    mul_one] at h
  simp_rw [moment_eq ht, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, sq T]
  exact h

theorem parseval_basis [Countable ι] (e : HilbertBasis ι ℂ X) : Parseval X := by
  intro T ht u p hu hp
  have h₁ := moment_square e ht (hu.add hp)
  have h₂ := moment_square e ht hu
  have h₃ := moment_square e ht hp
  have h := ((h₁.sub h₂).sub h₃).mul_right (1/2)
  have pol (x y : X) : inner ℝ x y = (‖x+y‖^2-‖x‖^2-‖y‖^2)*(1/2) := by
    linarith only [norm_add_sq_real x y]
  have ha := ((hu.add hp).norm.pow 2).intervalIntegrable (μ := volume) (-T) 0
  have hb := (hu.norm.pow 2).intervalIntegrable (μ := volume) (-T) 0
  have hc := (hp.norm.pow 2).intervalIntegrable (μ := volume) (-T) 0
  simp_rw [pol]
  erw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (ha.sub hb) hc,
    intervalIntegral.integral_sub ha hb, ← mul_assoc, mul_sub, mul_sub]
  simp_rw [moment_add T _ hu hp] at h
  exact h

omit [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X] in
theorem countable_coordinates [SecondCountableTopology X] (e : HilbertBasis ι ℂ X) :
    Countable ι := by
  let s := fun i ↦ Metric.ball (e i) (1/2)
  have hd : Pairwise (fun i j ↦ Disjoint (s i) (s j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hx := (dist_triangle (e i) x (e j)).trans_lt (add_lt_add
      (show dist (e i) x < 1/2 by rw [dist_comm]; exact hi) (Metric.mem_ball.mp hj))
    rw [dist_eq_norm] at hx
    have he := norm_sub_sq (𝕜 := ℂ) (e i) (e j)
    rw [e.orthonormal.inner_eq_zero hij, map_zero, e.orthonormal.1, e.orthonormal.1] at he
    nlinarith [norm_nonneg (e i - e j)]
  exact hd.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨e i, Metric.mem_ball_self (by norm_num)⟩)

theorem parseval_interval [SecondCountableTopology X] : Parseval X := by
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis ℂ X
  letI := countable_coordinates e
  exact parseval_basis e

#print axioms moment_eq
#print axioms moment_square
#print axioms parseval_basis
#print axioms countable_coordinates
#print axioms parseval_interval
end Helmholtz.WFA2
end
