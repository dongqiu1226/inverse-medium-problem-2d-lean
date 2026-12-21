import CircleModes

/-!
Lemma 3.2. Both signs of each nonzero Fourier mode are retained.
A unit-modulus sign for negative Hankel orders and the inverse power
of i occur in the density, before the Herglotz integral. The only
infinite-sum identification used below is a scalar Graf addition
formula at unequal radii; its application remains to be justified.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Bessel Helmholtz.Radial.Circle
namespace Helmholtz.Radial.SignedGraf

def band (N : ℕ) := Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem in_band {N : ℕ} {j : ℤ} : j ∈ band N ↔ j.natAbs ≤ N := by
  simp only [band, Finset.mem_Icc]
  omega

theorem band_step (N : ℕ) :
    band (N+1) = insert (-(N : ℤ)-1) (insert ((N : ℤ)+1) (band N)) := by
  ext j
  simp only [Finset.mem_insert, in_band]
  omega

theorem band_size (N : ℕ) : (band N).card = 2*N+1 := by
  induction N with
  | zero =>
    have h : band 0 = {0} := by ext j; simp [in_band]
    simp [h]
  | succ N ih =>
    have ha : -(N:ℤ)-1 ∉ insert ((N:ℤ)+1) (band N) := by
      simp only [Finset.mem_insert, in_band]
      omega
    have hb : (N:ℤ)+1 ∉ band N := by rw [in_band]; omega
    rw [band_step, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, ih]
    omega

def Recurrence (H : Profile) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ n : ℕ,
    H (n+2) t = ((2*(n+1 : ℝ)/t : ℝ) : ℂ) * H (n+1) t - H n t

def parity (j : ℤ) : ℂ := if j < 0 then (-1 : ℂ)^j.natAbs else 1

def sourceMode (H : Profile) (k r φ : ℝ) (j : ℤ) : ℂ :=
  (Complex.I ^ j)⁻¹ * parity j * H j.natAbs (k*r) * phase (-j) φ

def testMode (k v θ : ℝ) (j : ℤ) : ℂ :=
  Complex.I ^ j * J j (k*v) * phase j θ

def product (H : Profile) (k r φ v θ : ℝ) (j : ℤ) : ℂ :=
  testMode k v θ j * sourceMode H k r φ j

def approximation (H : Profile) (k r φ v θ : ℝ) (N : ℕ) : ℂ :=
  ∑ j ∈ band N, product H k r φ v θ j

theorem source_norm (H : Profile) (k r φ : ℝ) (j : ℤ) :
    ‖sourceMode H k r φ j‖ = ‖H j.natAbs (k*r)‖ := by
  have hp : ‖parity j‖ = 1 := by unfold parity; split <;> simp
  simp only [sourceMode, norm_mul, norm_inv, norm_zpow, hp, phase_norm,
    Complex.norm_I, one_zpow, inv_one, mul_one, one_mul]

theorem product_norm (H : Profile) (k r φ v θ : ℝ) (j : ℤ) :
    ‖product H k r φ v θ j‖ = ‖J j (k*v)‖ * ‖H j.natAbs (k*r)‖ := by
  simp only [product, testMode, norm_mul, source_norm, norm_zpow, phase_norm,
    Complex.norm_I, one_zpow, mul_one, one_mul]

theorem product_explicit (H : Profile) (k r φ v θ : ℝ) (j : ℤ) :
    product H k r φ v θ j =
      parity j * H j.natAbs (k*r) * J j (k*v) * phase j (θ-φ) := by
  have h : phase j (θ-φ) = phase j θ * phase (-j) φ := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hi : Complex.I ^ j ≠ 0 := zpow_ne_zero j Complex.I_ne_zero
  rw [product, testMode, sourceMode, h]
  field_simp
  <;> ring

def cost (C k : ℝ) (N : ℕ) : ℝ := C * (1 + (N : ℝ)/(2*k))^N

theorem envelope {H : Profile} (h : Nicholson H) (hr : Recurrence H)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ k r : ℝ, a ≤ k → 4 ≤ r → ∀ n : ℕ,
      ‖H n (k*r)‖ ≤ cost C k n := by
  obtain ⟨C,hC,h₀⟩ := low_orders h ha
  refine ⟨C,hC,?_⟩
  intro k r hk hr' n
  have hk' := ha.trans_le hk
  have hrr : 0 < r := by linarith
  obtain ⟨hz,ho⟩ := h₀ k r hk hr'
  refine (hankel_order (fun m => H m (k*r)) (t := k*r) (by positivity) hz ho
    (hr (k*r) (by positivity)) n).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  have hi : 2*(n : ℝ)/(k*r) ≤ n/(2*k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ (n:ℝ)*k)]
  linarith

theorem cost_mono {C k : ℝ} (hC : 0 ≤ C) (hk : 0 < k)
    {m n : ℕ} (hm : m ≤ n) : cost C k m ≤ cost C k n := by
  unfold cost
  apply mul_le_mul_of_nonneg_left _ hC
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (show 1 + (m:ℝ)/(2*k) ≤ 1 + n/(2*k) by gcongr) m) ?_
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hm

def q : ℝ := 7/8

theorem q_bounds : 0 < q ∧ q < 1 := by norm_num [q]

theorem factorial_power {u : ℝ} (hu : 0 ≤ u) {m : ℕ} (hm : 0 < (m : ℝ)) :
    (u/2)^m / (m.factorial : ℝ) ≤ (u/(2*(m:ℝ))*Real.exp 1)^m := by
  have he := Real.pow_div_factorial_le_exp (m : ℝ) hm.le m
  have hex : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    simpa only [mul_one] using Real.exp_nat_mul 1 m
  rw [hex] at he
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← mul_div_assoc, ← mul_pow,
    show u/(2*(m:ℝ))*(m:ℝ) = u/2 by field_simp]

theorem ratio {k v : ℝ} (hk : 0 < k) (hv : 0 ≤ v) (hv' : v ≤ 9/8)
    {m : ℝ} (hm : 16*k ≤ m) :
    k*v/(2*m)*Real.exp 1 * (1+m/(2*k)) ≤ q := by
  have hp : 0 < m := by linarith
  have hi : k/m ≤ 1/16 := (div_le_iff₀ hp).mpr (by linarith)
  calc
    _ = v * Real.exp 1 * (k/m/2 + 1/4) := by field_simp; ring
    _ ≤ (9/8) * 2.72 * ((1/16)/2 + 1/4) := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      gcongr
    _ ≤ q := by norm_num [q]

theorem term_bound {H : Profile} {C k r v : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hv : 0 ≤ v) (hv' : v ≤ 9/8) (h : ∀ n : ℕ, ‖H n (k*r)‖ ≤ cost C k n)
    (φ θ : ℝ) (j : ℤ) (hj : 16*k ≤ (j.natAbs : ℝ)) :
    ‖product H k r φ v θ j‖ ≤ C*q^j.natAbs := by
  have hm : 0 < (j.natAbs : ℝ) := by linarith
  rw [product_norm]
  have hb := (J_factorial_abs j (k*v) (by positivity)).trans
    (factorial_power (by positivity) hm)
  refine (mul_le_mul hb (h _) (norm_nonneg _) (by positivity)).trans ?_
  rw [cost, mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (ratio hk hv hv' hj) _) hC.le

theorem step_bound {H : Profile} {C k r v : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hv : 0 ≤ v) (hv' : v ≤ 9/8) (h : ∀ n : ℕ, ‖H n (k*r)‖ ≤ cost C k n)
    (φ θ : ℝ) (n : ℕ) (hn : 16*k ≤ (n : ℝ)) :
    ‖approximation H k r φ v θ (n+1) - approximation H k r φ v θ n‖ ≤
      2*C*q^(n+1) := by
  have ha : -(n:ℤ)-1 ∉ insert ((n:ℤ)+1) (band n) := by
    simp only [Finset.mem_insert, in_band]
    omega
  have hb : (n:ℤ)+1 ∉ band n := by rw [in_band]; omega
  have ha' : (-(n:ℤ)-1).natAbs = n+1 := by omega
  have hb' : ((n:ℤ)+1).natAbs = n+1 := by omega
  have hm : 16*k ≤ ((n+1 : ℕ) : ℝ) := by push_cast; linarith
  have hu := term_bound hC hk hv hv' h φ θ (-(n:ℤ)-1) (by rwa [ha'])
  have hw := term_bound hC hk hv hv' h φ θ ((n:ℤ)+1) (by rwa [hb'])
  rw [ha'] at hu
  rw [hb'] at hw
  rw [approximation, approximation, band_step, Finset.sum_insert ha,
    Finset.sum_insert hb, ← add_assoc, add_sub_cancel_right]
  exact (norm_add_le _ _).trans (by linarith)

def remainder (C : ℝ) (N : ℕ) := 2*C*q^(N+1)/(1-q)

theorem remainder_pos {C : ℝ} (hC : 0 < C) (N : ℕ) : 0 < remainder C N := by
  unfold remainder q
  positivity

theorem remainder_step (C : ℝ) (N : ℕ) :
    remainder C N = 2*C*q^(N+1) + remainder C (N+1) := by
  unfold remainder
  rw [pow_succ q (N+1)]
  unfold q
  ring

theorem telescoping {f : ℕ → ℂ} {C : ℝ} (hC : 0 < C) (N : ℕ)
    (h : ∀ n ≥ N, ‖f (n+1)-f n‖ ≤ 2*C*q^(n+1)) {z : ℂ}
    (hz : Tendsto f atTop (𝓝 z)) : ‖z - f N‖ ≤ remainder C N := by
  have he : ∀ n ≥ N, ‖f n-f N‖ + remainder C n ≤ remainder C N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hl := norm_add_le (f (n+1)-f n) (f n-f N)
      rw [sub_add_sub_cancel] at hl
      linarith [h n hn, remainder_step C n]
  apply le_of_tendsto (hz.sub_const _).norm
  filter_upwards [eventually_ge_atTop N] with n hn
  linarith [he n hn, remainder_pos hC n]

theorem kernel_error {H : Profile} {C k r v : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hv : 0 ≤ v) (hv' : v ≤ 9/8) (h : ∀ n : ℕ, ‖H n (k*r)‖ ≤ cost C k n)
    (φ θ : ℝ) (N : ℕ) (hN : 16*k ≤ (N : ℝ)) {G : ℂ}
    (hG : Tendsto (approximation H k r φ v θ) atTop (𝓝 G)) :
    ‖G - approximation H k r φ v θ N‖ ≤ remainder C N :=
  telescoping hC N (fun n hn => step_bound hC hk hv hv' h φ θ n
    (hN.trans (by exact_mod_cast hn))) hG

#print axioms in_band
#print axioms band_step
#print axioms band_size
#print axioms source_norm
#print axioms product_norm
#print axioms product_explicit
#print axioms envelope
#print axioms cost_mono
#print axioms q_bounds
#print axioms factorial_power
#print axioms ratio
#print axioms term_bound
#print axioms step_bound
#print axioms remainder_pos
#print axioms remainder_step
#print axioms telescoping
#print axioms kernel_error

end Helmholtz.Radial.SignedGraf
end
