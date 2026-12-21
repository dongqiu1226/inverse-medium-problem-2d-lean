import Mathlib

/-!
source/main.tex L1437–1543. Statements and conditional proofs for
point sources and geometrical optics.  The synthesis proof uses
Parseval sums of squared Fourier coefficients in both angular variables.
The WKB proof uses the actual scaled remainder and its two L² norms.
-/
noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped Real

namespace Helmholtz.Synthesis

abbrev Modes := ℤ × ℤ

/-- A two-variable Parseval argument.  It applies to complex multipliers
with arbitrary phases, including the conjugated first factor in L1461. -/
theorem mode_comparison (u v : Modes → ℂ) {r s C : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (fu : HasSum (fun m => ‖u m‖ ^ 2) (r ^ 2))
    (fv : HasSum (fun m => ‖v m‖ ^ 2) (s ^ 2))
    (bounds : ∀ m, ‖v m‖ ≤ C * ‖u m‖) :
    s ≤ C * r := by
  apply (sq_le_sq₀ hs (mul_nonneg hC hr)).mp
  rw [mul_pow]
  refine hasSum_le ?_ fv (fu.mul_left (C ^ 2))
  intro m
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bounds m) 2

/-- A version with the inequality reversed avoids dividing by coefficients
of the source. In particular the argument also treats zero data. -/
theorem mode_lower (u v : Modes → ℂ) {r s c : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (fu : HasSum (fun m => ‖u m‖ ^ 2) (r ^ 2))
    (fv : HasSum (fun m => ‖v m‖ ^ 2) (s ^ 2))
    (bounds : ∀ m, c * ‖u m‖ ≤ ‖v m‖) :
    c * r ≤ s := by
  apply (sq_le_sq₀ (mul_nonneg hc hr) hs).mp
  rw [mul_pow]
  refine hasSum_le ?_ (fu.mul_left (c ^ 2)) fv
  intro m
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (bounds m) 2

/-- The modulus of the two angular factors multiplies. This also
applies when the first factor has been complex conjugated. -/
theorem two_factors (p q : ℤ → ℂ) (m : Modes) (z : ℂ) {c M : ℝ}
    (hc : 0 ≤ c) (hp : c ≤ ‖p m.1‖) (hq : c ≤ ‖q m.2‖)
    (hP : ‖p m.1‖ ≤ M) (hQ : ‖q m.2‖ ≤ M) :
    c ^ 2 * ‖z‖ ≤ ‖p m.1 * q m.2 * z‖ ∧
    ‖p m.1 * q m.2 * z‖ ≤ M ^ 2 * ‖z‖ := by
  rw [norm_mul, norm_mul, sq, sq]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul hp hq hc (norm_nonneg _)) (norm_nonneg _),
    mul_le_mul_of_nonneg_right
      (mul_le_mul hP hQ (norm_nonneg _) ((norm_nonneg _).trans hP)) (norm_nonneg _)⟩

/-- L1472–1474. Reserve five powers of decay. Three pay the polynomial
row bound, two dominate k√k. The constant remains independent of k. -/
theorem tail_transfer {k D loss B N r : ℝ} (hk : 1 ≤ k)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hloss : loss ≤ k ^ 5)
    (h : r ≤ loss * (B * k ^ (-(D + 5))) * N) :
    r ≤ B * k ^ (-D) * N := by
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  apply h.trans
  calc
    _ ≤ k ^ 5 * (B * k ^ (-(D + 5))) * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hloss (by positivity)) hN
    _ = _ := by
      have e : k ^ (5 : ℕ) * k ^ (-(D + 5)) = k ^ (-D) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hk₀]
        congr 1
        norm_num
        <;> ring
      rw [← e]
      ring

section Fields

variable {I X Y Z K : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup K]

/-- The index i records (n₁,n₂,k), with the family running over all
admissible pairs in either order.  X and Y can be L²(Σ) and L²(B₁).
K is the Hilbert space of kernels on Σ², identifying HS norms with
kernel L² norms. V is the point-source difference, S the adjoint
product, e the far-field norm, N the L² contrast. -/
def SynthesisGoal (k e N : I → ℝ) (W : I → X →L[ℂ] Y) (V S : I → K) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ (∀ i, ‖W i‖ ≤ C / Real.sqrt (k i)) ∧
    ∀ D : ℝ, 0 < D → ∃ B : ℝ, 0 < B ∧ ∀ i,
      c * e i ≤ ‖V i‖ ∧
      ‖V i‖ ≤ C * e i + B * k i ^ (-D) * N i ∧
      ‖S i‖ ≤ C / (k i * Real.sqrt (k i)) * e i + B * k i ^ (-D) * N i

/-- The low modes factor through the incident synthesis map, and the
tail is one power smaller than a constant. -/
theorem operator_transfer (U : Z →L[ℂ] Y) (P : X →L[ℂ] Z) (W : X →L[ℂ] Y)
    {k M : ℝ} (hk : 1 ≤ k) (hM : 0 ≤ M)
    (hU : ‖U‖ ≤ M / Real.sqrt k) (hP : ‖P‖ ≤ M)
    (htail : ‖W - (U ∘L P)‖ ≤ M / k) :
    ‖W‖ ≤ (M ^ 2 + M) / Real.sqrt k := by
  have hp : 0 < k := zero_lt_one.trans_le hk
  have hs : Real.sqrt k ≤ k := Real.sqrt_le_self_iff.mpr (.inr hk)
  have hv : ‖W‖ ≤ ‖W - (U ∘L P)‖ + ‖U ∘L P‖ := by
    simpa only [sub_add_cancel] using norm_add_le (W - (U ∘L P)) (U ∘L P)
  refine hv.trans ?_
  calc
    _ ≤ M / Real.sqrt k + M / Real.sqrt k * M :=
      add_le_add (htail.trans (div_le_div_of_nonneg_left hM (by positivity) hs))
        ((opNorm_comp_le _ _).trans
          (mul_le_mul hU hP (norm_nonneg _) ((norm_nonneg _).trans hU)))
    _ = _ := by ring

/-- L1449–1458. This proof takes the angular mode formulas, two
Parseval representations and the high-mode product errors as inputs.
The norm energy of the adjoint data series must be justified separately
by the reality of the first correlation kernel. -/
theorem synthesis (k e N : I → ℝ) (W : I → X →L[ℂ] Y) (V S : I → K)
    (U : I → Z →L[ℂ] Y) (P : I → X →L[ℂ] Z) (Vlow Slow : I → K)
    (a aStar v vLow sLow : I → Modes → ℂ)
    {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hk : ∀ i, 1 ≤ k i) (he : ∀ i, 0 ≤ e i) (hN : ∀ i, 0 ≤ N i)
    (cut : ∀ i, ‖U i‖ ≤ M / Real.sqrt (k i))
    (mult : ∀ i, ‖P i‖ ≤ M)
    (high : ∀ i, ‖W i - (U i ∘L P i)‖ ≤ M / k i)
    (data : ∀ i, HasSum (fun m => ‖a i m‖ ^ 2) (e i ^ 2))
    (starData : ∀ i, HasSum (fun m => ‖aStar i m‖ ^ 2) (e i ^ 2))
    (allV : ∀ i, HasSum (fun m => ‖v i m‖ ^ 2) (‖V i‖ ^ 2))
    (lowV : ∀ i, HasSum (fun m => ‖vLow i m‖ ^ 2) (‖Vlow i‖ ^ 2))
    (lowS : ∀ i, HasSum (fun m => ‖sLow i m‖ ^ 2)
      ((k i * Real.sqrt (k i) * ‖Slow i‖) ^ 2))
    (low : ∀ i m, c ^ 2 * ‖a i m‖ ≤ ‖v i m‖)
    (upperV : ∀ i m, ‖vLow i m‖ ≤ M ^ 2 * ‖a i m‖)
    (upperS : ∀ i m, ‖sLow i m‖ ≤ M ^ 2 * ‖aStar i m‖)
    (tails : ∀ L : ℝ, 0 < L → ∃ B : ℝ, 0 < B ∧ ∀ i,
      ‖V i - Vlow i‖ ≤ k i * Real.sqrt (k i) * k i ^ 3 * (B * k i ^ (-L)) * N i ∧
      ‖S i - Slow i‖ ≤ k i ^ 3 * (B * k i ^ (-L)) * N i) :
    SynthesisGoal k e N W V S := by
  refine ⟨c ^ 2, M ^ 2 + M, by positivity, by positivity,
    fun i => operator_transfer (U i) (P i) (W i) (hk i) hM.le
      (cut i) (mult i) (high i), ?_⟩
  intro D hD
  obtain ⟨B, hB, ht⟩ := tails (D + 5) (by linarith)
  refine ⟨B, hB, ?_⟩
  intro i
  have hp : 0 < k i := zero_lt_one.trans_le (hk i)
  have hs : Real.sqrt (k i) ≤ k i := Real.sqrt_le_self_iff.mpr (.inr (hk i))
  have hv := mode_comparison (a i) (vLow i) (he i) (norm_nonneg (Vlow i)) (sq_nonneg M)
    (data i) (lowV i) (upperV i)
  have hstar := mode_comparison (aStar i) (sLow i) (he i)
    (show 0 ≤ k i * Real.sqrt (k i) * ‖Slow i‖ by positivity) (sq_nonneg M)
    (starData i) (lowS i) (upperS i)
  have hvLoss : k i * Real.sqrt (k i) * k i ^ 3 ≤ k i ^ 5 := by
    calc
      _ ≤ k i * k i * k i ^ 3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs hp.le) (by positivity)
      _ = _ := by ring
  have hsLoss : k i ^ 3 ≤ k i ^ 5 :=
    pow_le_pow_right₀ (hk i) (by decide)
  have ev := tail_transfer (hk i) hB.le (hN i) hvLoss (ht i).1
  have es := tail_transfer (hk i) hB.le (hN i) hsLoss (ht i).2
  have m : M ^ 2 * e i ≤ (M ^ 2 + M) * e i :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM.le) (he i)
  have hi : ‖Slow i‖ ≤ (M ^ 2 + M) / (k i * Real.sqrt (k i)) * e i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact hstar.trans m
  refine ⟨mode_lower (a i) (v i) (he i) (norm_nonneg _) (sq_nonneg c)
    (data i) (allV i) (low i), ?_, ?_⟩
  · have h := norm_add_le (V i - Vlow i) (Vlow i)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add ev (hv.trans m)).trans_eq (add_comm _ _))
  · have h := norm_add_le (S i - Slow i) (Slow i)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add es hi).trans_eq (add_comm _ _))

end Fields


/-! L1477–1516. One-dimensional statements along unit-speed rays.
The remaining PDE issue is constructing such smooth polar charts with
uniform bounds, which is separate from these ODE identities. -/

theorem equal_endpoints {l r : ℝ} (hlr : l < r) (f : ℝ → ℝ)
    (derivative : ∀ x ∈ Icc l r, HasDerivAt f 0 x) : f r = f l := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlr
    (fun y hy => (derivative y hy).continuousAt.continuousWithinAt)
    (fun y hy => derivative y (Ioo_subset_Icc_self hy))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hlr.ne'))

/-- L1480–1481. The second Jacobi equation is traversed in reverse,
so its terminal derivative is −1. -/
theorem jacobi_symmetry {r : ℝ} (hr : 0 < r)
    (j j' q q' K : ℝ → ℝ)
    (dj : ∀ t ∈ Icc 0 r, HasDerivAt j (j' t) t)
    (ddj : ∀ t ∈ Icc 0 r, HasDerivAt j' (-(K t * j t)) t)
    (dq : ∀ t ∈ Icc 0 r, HasDerivAt q (q' t) t)
    (ddq : ∀ t ∈ Icc 0 r, HasDerivAt q' (-(K t * q t)) t)
    (j₀ : j 0 = 0) (j'₀ : j' 0 = 1) (qᵣ : q r = 0) (q'ᵣ : q' r = -1) :
    j r = q 0 := by
  have h : ∀ t ∈ Icc 0 r, HasDerivAt (fun s => j' s * q s - j s * q' s) 0 t := by
    intro t ht
    have d := ((ddj t ht).mul (dq t ht)).sub ((dj t ht).mul (ddq t ht))
    rw [show -(K t * j t) * q t + j' t * q' t -
      (j' t * q' t + j t * -(K t * q t)) = 0 by ring] at d
    exact d
  simpa [j₀, j'₀, qᵣ, q'ᵣ] using equal_endpoints hr _ h

/-- The first polar transport equation preserves 8π j a². -/
theorem transport_amplitude {l r : ℝ} (hlr : l < r) (a a' j j' : ℝ → ℝ)
    (da : ∀ t ∈ Icc l r, HasDerivAt a (a' t) t)
    (dj : ∀ t ∈ Icc l r, HasDerivAt j (j' t) t)
    (transport : ∀ t ∈ Icc l r, 2 * j t * a' t + j' t * a t = 0)
    (initial : 8 * π * j l * (a l) ^ 2 = 1)
    (pos : 0 < j r) (realSign : 0 ≤ a r) :
    a r = (Real.sqrt (8 * π * j r))⁻¹ := by
  have h : ∀ t ∈ Icc l r, HasDerivAt (fun s => j s * (a s * a s)) 0 t := by
    intro t ht
    have d := (dj t ht).mul ((da t ht).mul (da t ht))
    have he : j' t * (a t * a t) + j t * (a' t * a t + a t * a' t) = 0 := by
      linear_combination a t * transport t ht
    rw [Pi.mul_apply, he] at d
    exact d
  have e : j r * (a r * a r) = j l * (a l * a l) := equal_endpoints hlr _ h
  have eq : 8 * π * j r * (a r) ^ 2 = 1 := by
    calc
      _ = 8 * π * (j r * (a r * a r)) := by ring
      _ = _ := by rw [e]; linarith only [initial]
  have hπ : 0 < 8 * π * j r := by positivity
  apply (sq_eq_sq₀ realSign (by positivity)).mp
  rw [inv_pow, Real.sq_sqrt hπ.le, ← one_div, eq_div_iff hπ.ne', mul_comm]
  exact eq

/-- The worst-case polar radius gives a uniform positive leading amplitude. -/
theorem amplitude_lower {j M : ℝ} (hj : 0 < j) (hM : j ≤ M) :
    (Real.sqrt (8 * π * M))⁻¹ ≤ (Real.sqrt (8 * π * j))⁻¹ := by
  exact inv_anti₀ (by positivity : 0 < Real.sqrt (8 * π * j))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM (by positivity)))

/-- Cancellation of the k² and k coefficients in the oscillatory
ansatz. Y is the transport vector field, Δ is the Euclidean Laplacian.
The sign agrees with the operator −Δ−k²n. -/
theorem transport_cancellation (k a b Ya Yb Δa Δb Δφ metric speed : ℂ)
    (hk : k ≠ 0) (eikonal : speed = metric)
    (zeroth : 2 * Ya + Δφ * a = 0) (hfirst : 2 * Yb + Δφ * b = -Δa) :
    k ^ 2 * (speed - metric) * (a + b / (Complex.I * k)) -
      Complex.I * k * (2 * (Ya + Yb / (Complex.I * k)) +
        Δφ * (a + b / (Complex.I * k))) -
      (Δa + Δb / (Complex.I * k)) = -Δb / (Complex.I * k) := by
  have hi : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero hk
  have e : 2 * (Ya + Yb / (Complex.I * k)) + Δφ * (a + b / (Complex.I * k)) =
      (2 * Ya + Δφ * a) + (2 * Yb + Δφ * b) / (Complex.I * k) := by ring
  rw [eikonal, sub_self, mul_zero, zero_mul, e, zeroth, hfirst, zero_add,
    mul_div_cancel₀ _ hi]
  ring

/-- Constants in the local H² and final kernel bounds. -/
def localConstant (A : ℝ) := 2 * A ^ 2 + (1 + A) * A

def finalConstant (A : ℝ) := A * localConstant A + localConstant A + 3 * A

/-- L1518–1542. t=√k, so the smoothing radius is 1/t.
F is the residual, S the free correction due to the outer cutoff,
and H the scaled H² norm of the local correction. -/
theorem local_correction {t A F S H : ℝ} (ht : 1 ≤ t) (hA : 0 ≤ A)
    (residual : F ≤ A * (1 / t + (t ^ 2)⁻¹ / (1 / t)))
    (outer : S ≤ A / t ^ 5)
    (cutoff : H ≤ A / t ^ 2 * F + (1 + A * t ^ 2) * S) :
    H ≤ localConstant A / t ^ 3 := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hf : F ≤ 2 * A / t := by
    refine residual.trans_eq ?_
    field_simp
    <;> ring
  have hcoeff : 1 + A * t ^ 2 ≤ (1 + A) * t ^ 2 := by nlinarith
  calc
    _ ≤ _ := cutoff
    _ ≤ A / t ^ 2 * (2 * A / t) + (1 + A) * t ^ 2 * (A / t ^ 5) :=
      add_le_add (mul_le_mul_of_nonneg_left hf (by positivity))
        ((mul_le_mul_of_nonneg_left outer (by positivity)).trans
          (mul_le_mul_of_nonneg_right hcoeff (by positivity)))
    _ = _ := by
      unfold localConstant
      field_simp
      <;> ring

/-- L1540–1542. The boundary trace loses √k, and the scaled embedding
loses k. The error from undoing smoothing costs A k^(-3/2). -/
theorem restored_correction {t A H Rint Rtrace Rsup : ℝ}
    (ht : 1 ≤ t) (hA : 0 ≤ A) (hH : H ≤ localConstant A / t ^ 3)
    (interior : Rint ≤ H + A / t ^ 3)
    (htrace : Rtrace ≤ A * t * H + A / t ^ 3)
    (embedding : Rsup ≤ A * t ^ 2 * H + A / t ^ 3) :
    Rint ≤ finalConstant A / t ^ 3 ∧
    Rtrace ≤ finalConstant A / t ^ 2 ∧ Rsup + 2 * A ≤ finalConstant A := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  have hB : 0 ≤ localConstant A := by unfold localConstant; positivity
  have hAB := mul_nonneg hA hB
  have h₁ : A / t ^ 3 ≤ A / t ^ 2 :=
    div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_right₀ ht (by decide))
  have h₂ : A / t ^ 3 ≤ A := div_le_self hA (one_le_pow₀ ht)
  refine ⟨?_, ?_, ?_⟩
  · refine (interior.trans (add_le_add hH le_rfl)).trans ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold finalConstant
    linarith
  · refine (htrace.trans (add_le_add (mul_le_mul_of_nonneg_left hH (by positivity)) h₁)).trans ?_
    rw [show A * t * (localConstant A / t ^ 3) =
      A * localConstant A / t ^ 2 by field_simp <;> ring, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold finalConstant
    linarith
  · have h₃ := embedding.trans
      (add_le_add (mul_le_mul_of_nonneg_left hH (by positivity)) h₂)
    rw [show A * t ^ 2 * (localConstant A / t ^ 3) =
      A * localConstant A / t by field_simp <;> ring] at h₃
    unfold finalConstant
    linarith [div_le_self hAB ht]



abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Pair := Plane × Plane

/-- E₀ from L1479. -/
def separated (b δ : ℝ) : Set Pair :=
  {p | ‖p.1‖ = b ∧ ‖p.2‖ = b ∧ δ ≤ ‖p.1 - p.2‖}

def diskCircle (b : ℝ) : Set Pair := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ = b}

def expansionDomain (b δ : ℝ) : Set Pair :=
  separated b δ ∪ {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = b}

/-- The amplitudes are represented by functions on an open neighborhood
of the compact set. Derivatives are ambient derivatives, so no choice of
a normal derivative on the circle is made by the restricted norm. -/
def CBound (E : Set Pair) (n : ℕ) (A : ℝ) (f : Pair → ℝ) : Prop :=
  ∃ U : Set Pair, IsOpen U ∧ E ⊆ U ∧ ContDiffOn ℝ n f U ∧
    ∀ p ∈ E, |f p| ≤ A ∧ ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j f p‖ ≤ A

theorem CBound.mono {E : Set Pair} {n : ℕ} {A C : ℝ} {f : Pair → ℝ}
    (h : CBound E n A f) (hAC : A ≤ C) : CBound E n C f := by
  obtain ⟨U, hu, hs, hd, hb⟩ := h
  exact ⟨U, hu, hs, hd, fun p hp =>
    ⟨(hb p hp).1.trans hAC, fun j hj => ((hb p hp).2 j hj).trans hAC⟩⟩

theorem CBound.value {E : Set Pair} {n : ℕ} {A : ℝ} {f : Pair → ℝ}
    (h : CBound E n A f) {p : Pair} (hp : p ∈ E) : |f p| ≤ A := by
  obtain ⟨_, _, _, _, hb⟩ := h
  exact (hb p hp).1

/-- A real amplitude pair. -/
def leading (k d a b : ℝ) : ℂ :=
  Complex.exp (((k * d + π / 4 : ℝ) : ℂ) * Complex.I) *
    ((a : ℂ) + (b : ℂ) / (Complex.I * (k : ℂ)))

theorem leading_norm {k d a b A : ℝ} (hk : 1 ≤ k) (ha : |a| ≤ A) (hb : |b| ≤ A) :
    ‖leading k d a b‖ ≤ 2 * A := by
  have hp : 0 < k := zero_lt_one.trans_le hk
  rw [leading, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hp, two_mul]
  exact add_le_add ha ((div_le_self (abs_nonneg _) hk).trans hb)

def l2 (μ : Measure Pair) (f : Pair → ℂ) : ℝ :=
  Real.sqrt (∫ p, ‖f p‖ ^ 2 ∂μ)

/-- M denotes the admissible family of media, and σ is the arc-length
measure on the observation circle, viewed as a measure on the plane.
The same data determine both the trace and the interior remainder. -/
structure OpticsData (M : Type*) where
  b : ℝ
  δ : ℝ
  σ : Measure Plane
  d : M → Pair → ℝ
  j : M → Pair → ℝ
  a : M → Pair → ℝ
  b₁ : M → Pair → ℝ
  G : M → ℝ → Pair → ℂ

namespace OpticsData

variable {M : Type*} (o : OpticsData M)

def μint : Measure Pair :=
  ((volume : Measure Plane).prod o.σ).restrict (diskCircle o.b)

def μtrace : Measure Pair :=
  (o.σ.prod o.σ).restrict (separated o.b o.δ)

def scaled (m : M) (k : ℝ) (p : Pair) : ℂ :=
  (Real.sqrt k : ℂ) * o.G m k p

def R (m : M) (k : ℝ) (p : Pair) : ℂ :=
  o.scaled m k p - leading k (o.d m p) (o.a m p) (o.b₁ m p)

/-- L1483–1497. Both integrability hypotheses prevent a divergent
integral from satisfying the remainder bound by convention. -/
def OpticsGoal : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : M,
    CBound (expansionDomain o.b o.δ) 3 C (o.a m) ∧
    CBound (expansionDomain o.b o.δ) 1 C (o.b₁ m) ∧
    (∀ p ∈ expansionDomain o.b o.δ,
      o.a m p = (Real.sqrt (8 * π * o.j m p))⁻¹ ∧ c ≤ o.a m p) ∧
    ∀ k : ℝ, 1 ≤ k →
      (∀ p ∈ expansionDomain o.b o.δ, o.scaled m k p =
        leading k (o.d m p) (o.a m p) (o.b₁ m p) + o.R m k p) ∧
      MemLp (o.R m k) 2 o.μtrace ∧ MemLp (o.R m k) 2 o.μint ∧
      l2 o.μtrace (o.R m k) ≤ C / k ∧
      l2 o.μint (o.R m k) ≤ C / (k * Real.sqrt k) ∧
      ∀ p ∈ diskCircle o.b, ‖o.scaled m k p‖ ≤ C

/-- L1518–1542. Intermediate estimates before optimizing ε and
combining the trace and Sobolev losses. They are hypotheses about the
specific remainder defined above. F,S,H need only be local upper bounds. -/
def CorrectionBounds (A : ℝ) : Prop :=
  ∀ m k, 1 ≤ k →
    MemLp (o.R m k) 2 o.μtrace ∧ MemLp (o.R m k) 2 o.μint ∧
    ∃ F S H : ℝ,
      F ≤ A * (1 / Real.sqrt k + k⁻¹ / (1 / Real.sqrt k)) ∧
      S ≤ A / (Real.sqrt k) ^ 5 ∧
      H ≤ A / k * F + (1 + A * k) * S ∧
      l2 o.μint (o.R m k) ≤ H + A / (Real.sqrt k) ^ 3 ∧
      l2 o.μtrace (o.R m k) ≤ A * Real.sqrt k * H + A / (Real.sqrt k) ^ 3 ∧
      ∀ p ∈ diskCircle o.b, ‖o.R m k p‖ ≤ A * k * H + A / (Real.sqrt k) ^ 3

/-- L1483–1497. Conditional proof. The optical distance, amplitudes,
Jacobian and uniform intermediate estimates are separate PDE inputs.
The interior sup norm conclusion is pointwise, hence also essential. -/
theorem optics {A J : ℝ} (hA : 0 < A) (hJ : 0 < J)
    (h₀ : ∀ m, CBound (expansionDomain o.b o.δ) 3 A (o.a m))
    (h₁ : ∀ m, CBound (expansionDomain o.b o.δ) 1 A (o.b₁ m))
    (jac : ∀ m p, p ∈ expansionDomain o.b o.δ →
      0 < o.j m p ∧ o.j m p ≤ J ∧ o.a m p = (Real.sqrt (8 * π * o.j m p))⁻¹)
    (estimate : o.CorrectionBounds A) : o.OpticsGoal := by
  have hB : 0 ≤ localConstant A := by unfold localConstant; positivity
  have hC : A ≤ finalConstant A := by
    unfold finalConstant
    linarith [mul_nonneg hA.le hB]
  refine ⟨(Real.sqrt (8 * π * J))⁻¹, finalConstant A, by positivity, hA.trans_le hC,
    fun m => ⟨(h₀ m).mono hC, (h₁ m).mono hC, ?_, ?_⟩⟩
  · intro p hp
    obtain ⟨hj, hj', eq⟩ := jac m p hp
    exact ⟨eq, (amplitude_lower hj hj').trans_eq eq.symm⟩
  · intro k hk
    have hk₀ : 0 < k := zero_lt_one.trans_le hk
    have ht := Real.one_le_sqrt.mpr hk
    have hsq := Real.sq_sqrt hk₀.le
    obtain ⟨hMt, hMi, F, S, H, residual, outer, cutoff, hi, htr, hem⟩ := estimate m k hk
    have hH := local_correction (F := F) (S := S) (H := H) ht hA.le
      (by rw [hsq]; exact residual) outer (by rw [hsq]; exact cutoff)
    have main := restored_correction
      (Rsup := A * (Real.sqrt k) ^ 2 * H + A / (Real.sqrt k) ^ 3)
      (Rint := l2 o.μint (o.R m k)) (Rtrace := l2 o.μtrace (o.R m k))
      ht hA.le hH hi htr le_rfl
    refine ⟨?_, hMt, hMi, ?_, ?_, ?_⟩
    · intro p _
      rw [R, add_comm, sub_add_cancel]
    · rw [hsq] at main
      exact main.2.1
    · have he : (Real.sqrt k) ^ 3 = k * Real.sqrt k := by
        rw [pow_succ, hsq]
      rw [he] at main
      exact main.1
    · intro p hp
      have hp' : p ∈ expansionDomain o.b o.δ :=
        Or.inr ⟨hp.1.le, hp.2⟩
      have lead := leading_norm (d := o.d m p) hk ((h₀ m).value hp') ((h₁ m).value hp')
      have hv := (restored_correction ht hA.le hH hi htr
        (Rsup := ‖o.R m k p‖) (by rw [hsq]; exact hem p hp)).2.2
      have he : o.scaled m k p = o.R m k p + leading k (o.d m p) (o.a m p) (o.b₁ m p) :=
        (sub_add_cancel _ _).symm
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add le_rfl lead).trans hv)

end OpticsData


open scoped ComplexConjugate

section Correlation

open scoped ComplexConjugate

variable {X D : Type*} [MeasurableSpace X] [MeasurableSpace D]
  (μ : Measure X) (σ : Measure D) [SFinite μ] [SFinite σ]

/-- Integrand of the product of a field pairing and its conjugate. -/
def pairDensity (K : D → X → ℂ) (g : X → ℂ) (d : D) (p : X × X) : ℂ :=
  (K d p.1 * g p.1) * conj (K d p.2 * g p.2)

theorem pairing_energy (K : D → X → ℂ) (g : X → ℂ)
    (hi : Integrable (Function.uncurry (pairDensity K g)) (σ.prod (μ.prod μ))) :
    ((∫ d, ‖∫ x, K d x * g x ∂μ‖ ^ 2 ∂σ : ℝ) : ℂ) =
    ∫ p, (∫ d, pairDensity K g d p ∂σ) ∂μ.prod μ := by
  rw [← integral_complex_ofReal, ← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with d
  unfold pairDensity
  rw [integral_prod_mul (fun x => K d x * g x) (fun y => conj (K d y * g y)),
    integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem correlation_factor (K : D → X → ℂ) (g : X → ℂ) (p : X × X) :
    (∫ d, pairDensity K g d p ∂σ) =
    (∫ d, K d p.1 * conj (K d p.2) ∂σ) * (g p.1 * conj (g p.2)) := by
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with d
  unfold pairDensity
  rw [map_mul]
  ring

/-- L1461. With real correlation kernel the first factor can be
conjugated without changing the angular L² energy. Applying this
identity to each incident column and integrating gives the HS version. -/
theorem transpose_adjoint_energy (K : D → X → ℂ) (g : X → ℂ)
    (realKernel : ∀ᵐ p : X × X ∂μ.prod μ,
      conj (∫ d, K d p.1 * conj (K d p.2) ∂σ) =
        ∫ d, K d p.1 * conj (K d p.2) ∂σ)
    (h₁ : Integrable (Function.uncurry (pairDensity K g)) (σ.prod (μ.prod μ)))
    (h₂ : Integrable (Function.uncurry (pairDensity (fun d x => conj (K d x)) g))
      (σ.prod (μ.prod μ))) :
    (∫ d, ‖∫ x, K d x * g x ∂μ‖ ^ 2 ∂σ) =
      ∫ d, ‖∫ x, conj (K d x) * g x ∂μ‖ ^ 2 ∂σ := by
  apply Complex.ofReal_injective
  rw [pairing_energy μ σ K g h₁, pairing_energy μ σ (fun d x => conj (K d x)) g h₂]
  apply integral_congr_ae
  filter_upwards [realKernel] with p hp
  rw [correlation_factor σ K, correlation_factor σ (fun d x => conj (K d x))]
  congr 1
  rw [← hp, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with d
  rw [map_mul]

/-- L1461. The two-variable Hilbert–Schmidt kernel version, with an
independent incoming angular measure τ.  g e x is the product of the
contrast and the second total field. Integrability on the two product
spaces is explicit. -/
theorem transpose_adjoint_hs {E : Type*} [MeasurableSpace E] (τ : Measure E)
    [SFinite τ] (K : D → X → ℂ) (g : E → X → ℂ)
    (realKernel : ∀ᵐ p : X × X ∂μ.prod μ,
      conj (∫ d, K d p.1 * conj (K d p.2) ∂σ) =
        ∫ d, K d p.1 * conj (K d p.2) ∂σ)
    (h₁ : ∀ᵐ e ∂τ, Integrable (Function.uncurry (pairDensity K (g e)))
      (σ.prod (μ.prod μ)))
    (h₂ : ∀ᵐ e ∂τ, Integrable
      (Function.uncurry (pairDensity (fun d x => conj (K d x)) (g e)))
      (σ.prod (μ.prod μ)))
    (i₁ : Integrable (fun p : D × E => ‖∫ x, K p.1 x * g p.2 x ∂μ‖ ^ 2)
      (σ.prod τ))
    (i₂ : Integrable (fun p : D × E => ‖∫ x, conj (K p.1 x) * g p.2 x ∂μ‖ ^ 2)
      (σ.prod τ)) :
    Real.sqrt (∫ p : D × E, ‖∫ x, K p.1 x * g p.2 x ∂μ‖ ^ 2 ∂σ.prod τ) =
      Real.sqrt (∫ p : D × E, ‖∫ x, conj (K p.1 x) * g p.2 x ∂μ‖ ^ 2 ∂σ.prod τ) := by
  rw [integral_prod_symm _ i₁, integral_prod_symm _ i₂]
  congr 1
  apply integral_congr_ae
  filter_upwards [h₁, h₂] with e he₁ he₂
  exact transpose_adjoint_energy μ σ K (g e) realKernel he₁ he₂

end Correlation

/-- The scalar coefficient from the angular identity at L1464–1465. -/
def sourceMultiplier (k : ℝ) (j : ℤ) (H : ℂ) : ℂ :=
  Complex.I ^ (1 - j) / 4 * (Real.sqrt k : ℂ) * H

/-- The b-dependence matters since Nicholson's estimates are at kb. -/
theorem source_modulus {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) (j : ℤ) (H : ℂ) :
    ‖sourceMultiplier k j H‖ = Real.sqrt (k * b * ‖H‖ ^ 2 / (16 * b)) := by
  rw [← Real.sqrt_sq (norm_nonneg (sourceMultiplier k j H))]
  congr 1
  rw [sourceMultiplier, norm_mul, norm_mul, norm_div, norm_zpow,
    Complex.norm_I, one_zpow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg k), mul_pow, mul_pow,
    Real.sq_sqrt hk]
  field_simp
  <;> ring

/-- L1467–1469. The lower bound holds for every order; for the upper
bound use the propagating regime at λ=a/b. -/
theorem source_bounds {k b L U : ℝ} (hk : 0 ≤ k) (hb : 0 < b) (j : ℤ) (H : ℂ) :
    (L ≤ k * b * ‖H‖ ^ 2 →
      Real.sqrt (L / (16 * b)) ≤ ‖sourceMultiplier k j H‖) ∧
    (k * b * ‖H‖ ^ 2 ≤ U →
      ‖sourceMultiplier k j H‖ ≤ Real.sqrt (U / (16 * b))) := by
  rw [source_modulus hk hb]
  constructor <;> intro h <;>
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h (by positivity))

#print axioms transpose_adjoint_hs
#print axioms source_modulus
#print axioms source_bounds

/-- L1472–1473. Each high angular mode is rapidly decaying, and the
resolvent factor costs one power of k. A second power pays for the sum
over all nonzero integer modes. Low modes, in particular j=0, have
already been removed from g. -/
theorem tail_energy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X) (g : ℤ → X) {k L A C : ℝ}
    (hk : 1 ≤ k) (hL : 0 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (factor : ‖B‖ ≤ A * k) (zero : g 0 = 0)
    (mode : ∀ j : ℤ, ‖g j‖ ≤ C * (k + |(j : ℝ)|) ^ (-(L + 2))) :
    ∃ E : ℝ, HasSum (fun j => ‖B (g j)‖ ^ 2) E ∧
      Real.sqrt E ≤ A * C * k ^ (-L) *
        Real.sqrt (∑' j : ℤ, 1 / (j : ℝ) ^ 2) := by
  let M := A * C * k ^ (-L)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hM : 0 ≤ M := by unfold M; positivity
  have bound (j : ℤ) : ‖B (g j)‖ ^ 2 ≤ M ^ 2 * (1 / (j : ℝ) ^ 2) := by
    by_cases hj : j = 0
    · simp [hj, zero]
    have hp : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
    have hmajor : k * k ^ L * |(j : ℝ)| ≤ (k + |(j : ℝ)|) ^ (L + 2) := by
      rw [Real.rpow_add (by positivity), Real.rpow_two]
      calc
        _ = k ^ L * (k * |(j : ℝ)|) := by ring
        _ ≤ _ := mul_le_mul
          (Real.rpow_le_rpow hk₀.le (le_add_of_nonneg_right hp.le) hL)
          (by nlinarith [mul_nonneg hk₀.le hp.le, sq_nonneg k, sq_nonneg |(j : ℝ)|])
          (by positivity) (by positivity)
    have hdecay : (k + |(j : ℝ)|) ^ (-(L + 2)) ≤
        (k * k ^ L * |(j : ℝ)|)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) hmajor
    have hval : ‖B (g j)‖ ≤ M * |(j : ℝ)|⁻¹ := by
      calc
        _ ≤ A * k * ‖g j‖ := B.le_of_opNorm_le factor _
        _ ≤ A * k * (C * (k * k ^ L * |(j : ℝ)|)⁻¹) :=
          mul_le_mul_of_nonneg_left ((mode j).trans (mul_le_mul_of_nonneg_left hdecay hC))
            (by positivity)
        _ = _ := by
          unfold M
          rw [Real.rpow_neg hk₀.le]
          field_simp
          <;> ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hval 2
    rw [mul_pow, inv_pow, sq_abs, ← one_div] at hsq
    exact hsq
  have hu := ((Real.summable_one_div_int_pow (p := 2)).mpr (by decide)).hasSum.mul_left
    (M ^ 2)
  have hl : Summable (fun j => ‖B (g j)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) bound hu.summable
  refine ⟨_, hl.hasSum, ?_⟩
  have h := Real.sqrt_le_sqrt (hasSum_le bound hl.hasSum hu)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM] at h
  exact h

/-- L1531–1532. A common positive lower bound on the radial components
gives an explicit nonstationary phase constant. -/
theorem radial_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν u v : E) {β : ℝ} (hβ : 0 < β)
    (hν : ‖ν‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h₁ : β ≤ inner ℝ ν u) (h₂ : β ≤ inner ℝ ν v) :
    2 * β ^ 2 ≤ 1 + inner ℝ u v := by
  have cs := real_inner_le_norm ν (u + v)
  rw [inner_add_right, hν, one_mul] at cs
  have h : 2 * β ≤ ‖u + v‖ := by linarith
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [norm_add_sq_real, hu, hv] at hs
  linarith

#print axioms pairing_energy
#print axioms correlation_factor
#print axioms transpose_adjoint_energy
#print axioms tail_energy
#print axioms radial_phase

#print axioms mode_comparison
#print axioms mode_lower
#print axioms two_factors
#print axioms tail_transfer
#print axioms operator_transfer
#print axioms synthesis
#print axioms equal_endpoints
#print axioms jacobi_symmetry
#print axioms transport_amplitude
#print axioms amplitude_lower
#print axioms transport_cancellation
#print axioms local_correction
#print axioms restored_correction
#print axioms CBound.mono
#print axioms CBound.value
#print axioms leading_norm
#print axioms OpticsData.optics

end Helmholtz.Synthesis

end
