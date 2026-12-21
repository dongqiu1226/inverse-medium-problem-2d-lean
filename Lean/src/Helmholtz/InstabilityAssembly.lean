import Helmholtz.Instability
import Helmholtz.InstabilityGenerator
import Helmholtz.InstabilityRates

/-!
# Assembly of the high-frequency estimates

The algebra-valued scattering operator and the HS-valued generator have
different ambient spaces. The hypotheses describe the remaining analytic
interfaces, including the embedding, product estimates and the evolution.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace Helmholtz.Instability

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Lines 2560–2581. V has the Hilbert–Schmidt norm, op is the
operator norm on the same fields, Z the normed space of exterior operators,
and sandwich u R v represents u* R v. The scalar i/(4π) is included in R
and the remainders. I, R and the mixed product are fixed data. -/
def TransportInput {V Z : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Z]
    (kMin : ℝ) (B : ℝ → ℝ → ℝ → H) (op : V → ℝ) (I : ℝ → V)
    (R : ℕ → ℝ → ℝ → ℝ → Z) (sandwich : V → Z → V → H) : Prop :=
  (∀ u A v, ‖sandwich u A v‖ ≤ op u * ‖A‖ * ‖v‖) ∧
  ∀ m : ℕ, ∃ (L n : ℕ) (C N₀ : ℝ), 0 < C ∧ 1 ≤ N₀ ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ k : ℝ, max 1 kMin ≤ k → ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      0 ≤ op (I k) ∧ op (I k) ≤ C * k^(-(1/2:ℝ)) ∧ ‖I k‖ ≤ C ∧
      ‖R m N k b‖ ≤ C * N^L ∧ ∃ w : Fin n → H,
        iteratedDeriv m (B N k) b =
          (k^2 : ℝ) • (sandwich (I k) (R m N k b) (I k) + ∑ t, w t) ∧
        ∀ t, ∃ i j : ℕ, i+j ≤ m ∧ ‖w t‖ ≤
          C * (((k⁻¹)^(i+1))⁻¹ * (k⁻¹)^(m+4) * ((k⁻¹)^(j+1))⁻¹) * N^L

/-- Lemma 6.3 conditional on the transport and localization estimates.
Both the number of terms and all constants are independent of J. -/
theorem generator_from_transport {V Z : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Z]
    {kMin : ℝ} {B : ℝ → ℝ → ℝ → H} {op : V → ℝ} {I : ℝ → V}
    {R : ℕ → ℝ → ℝ → ℝ → Z} {sandwich : V → Z → V → H}
    (ht : TransportInput kMin B op I R sandwich) : GeneratorGrowthGoal kMin B := by
  intro m
  obtain ⟨L, n, C, N₀, hC, hN₀, h⟩ := ht.2 m
  let P := C^3+(n:ℝ)*C
  have hP : 0 < P := by unfold P; positivity
  refine ⟨L, 2*P, N₀, by positivity, hN₀, ?_⟩
  intro N hN k hk b hb
  have hn : 0 ≤ N := zero_le_one.trans (hN₀.trans hN)
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  have hk' : k⁻¹ ≤ 1 := by rw [inv_eq_one_div]; exact (div_le_one hk0).mpr hk1
  obtain ⟨hop0, hop, hhs, hR, w, he, hw⟩ := h N hN k hk b hb
  have hC' : C^3 ≤ P := le_add_of_nonneg_right (by positivity)
  have hz : ‖sandwich (I k) (R m N k b) (I k)‖ ≤ C^3 * k^(-(1/2:ℝ)) * N^L := by
    refine (ht.1 _ _ _).trans ?_
    calc
      _ ≤ C * k^(-(1/2:ℝ)) * (C*N^L) * C :=
        mul_le_mul (mul_le_mul hop hR (norm_nonneg _) (by positivity))
          hhs (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : ‖∑ t, w t‖ ≤ P * k^(-(2 : ℝ)) * N^L := by
    have heq : k^(-(2:ℝ)) = (k⁻¹)^2 := by rw [Real.rpow_neg hk0.le]; norm_num
    rw [heq]
    calc
      _ ≤ ∑ t, ‖w t‖ := norm_sum_le _ _
      _ ≤ ∑ _t : Fin n, C * (k⁻¹)^2 * N^L := by
        apply Finset.sum_le_sum
        intro t _
        obtain ⟨i, j, hij, hwt⟩ := hw t
        exact hwt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (absorb_field_losses (inv_pos.mpr hk0) hk' hij) hC.le) (pow_nonneg hn L))
      _ = ((n:ℝ)*C) * (k⁻¹)^2 * N^L := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show (n:ℝ)*C ≤ P by unfold P; exact le_add_of_nonneg_left (by positivity))
        (sq_nonneg _)) (pow_nonneg hn L)
  apply generator_growth L hk1 hn hP.le
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add (hz.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC'
      (Real.rpow_nonneg hk0.le _)) (pow_nonneg hn L))) hsum)

section Mixed
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    [StarModule ℝ A] [ContinuousStar A]

/-- The two ideal inequalities, in multiplication order. No bound for the
HS norm of an infinite-dimensional unitary is assumed. -/
structure IdealBounds (ι : H →L[ℝ] A) : Prop where
  injective : Function.Injective ι
  left : ∀ (v : H) (y : A), ∃ w : H, ι w = star (ι v) * y ∧ ‖w‖ ≤ ‖y‖ * ‖v‖
  right : ∀ (x : A) (v : H), ∃ w : H, ι w = star x * ι v ∧ ‖w‖ ≤ ‖x‖ * ‖v‖

/-- The product rule in the operator algebra combined with the two ideal
inequalities gives the required Hilbert–Schmidt estimate at each even j.
The link hypothesis identifies the derivatives through the HS inclusion. -/
theorem hs_leibniz {ι : H →L[ℝ] A} (ideal : IdealBounds ι)
    {S : ℝ → A} {B : ℝ → H} (j : ℕ) (hj : j % 2 = 0)
    (hf : ContDiffAt ℝ j (fun b => star (S b)) 0)
    (hg : ContDiffAt ℝ j (deriv S) 0)
    (link : ι (iteratedDeriv j B 0) = iteratedDeriv j ((fun b => star (S b)) * deriv S) 0)
    {P ε : ℝ} (hP : 0 ≤ P)
    (hpoly : ∀ i ≤ j+1, ‖iteratedDeriv i S 0‖ ≤ P)
    (hodd : ∀ i ≤ j+1, i % 2 = 1 →
      ∃ v : H, ι v = iteratedDeriv i S 0 ∧ ‖v‖ ≤ ε) :
    ‖iteratedDeriv j B 0‖ ≤ (2:ℝ)^j * (P * ε) := by
  classical
  have hprod : ∀ i : ℕ, ∃ w : H, i ≤ j →
      ι w = star (iteratedDeriv i S 0) * iteratedDeriv (j-i+1) S 0 ∧ ‖w‖ ≤ P * ε := by
    intro i
    by_cases hi : i ≤ j
    · by_cases ho : i % 2 = 1
      · obtain ⟨v, hv, hvs⟩ := hodd i (by omega) ho
        obtain ⟨w, hw, hws⟩ := ideal.left v (iteratedDeriv (j-i+1) S 0)
        rw [hv] at hw
        exact ⟨w, fun _ => ⟨hw, hws.trans (mul_le_mul (hpoly (j-i+1) (by omega))
          hvs (norm_nonneg _) hP)⟩⟩
      · obtain ⟨v, hv, hvs⟩ := hodd (j-i+1) (by omega) (by omega)
        obtain ⟨w, hw, hws⟩ := ideal.right (iteratedDeriv i S 0) v
        rw [hv] at hw
        exact ⟨w, fun _ => ⟨hw, hws.trans (mul_le_mul (hpoly i (by omega))
          hvs (norm_nonneg _) hP)⟩⟩
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  choose w hw using hprod
  have eq : iteratedDeriv j B 0 = ∑ i ∈ Finset.range (j+1), j.choose i • w i := by
    apply ideal.injective
    rw [link, iteratedDeriv_mul hf hg, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [iterated_adjoint, ← iteratedDeriv_succ', map_nsmul, nsmul_eq_mul,
      (hw i hle).1, mul_assoc]
  have hchoose : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2:ℝ)^j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [eq, ← hchoose, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hn : ‖j.choose i • w i‖ ≤ (j.choose i : ℝ) * ‖w i‖ := by apply norm_nsmul_le
  exact hn.trans (mul_le_mul_of_nonneg_left (hw i hle).2 (by positivity))

/-- Lines 2590–2592, uniform over all even j ≤ n = 2R-1. The odd-decay
input is used at the larger order a+s to absorb the polynomial loss. -/
theorem jets_from_odd {ι : H →L[ℝ] A} (ideal : IdealBounds ι)
    {R J n : ℕ} (hn : n+1 = 2*R) (hJ : 3 ≤ J) {a s P : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) (hP : 0 < P)
    {S : ℝ → ℝ → ℝ → A} {B : ℝ → ℝ → ℝ → H}
    (odd : OddVariationsGoal R S ι)
    (analytic : ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J),
      (∀ i ≤ 2*R, ‖iteratedDeriv i (S N k) 0‖ ≤ P * N^s) ∧
      ∀ j ≤ n, ContDiffAt ℝ j (fun b => star (S N k b)) 0 ∧
        ContDiffAt ℝ j (deriv (S N k)) 0 ∧
        ι (iteratedDeriv j (B N k) 0) =
          iteratedDeriv j ((fun b => star (S N k b)) * deriv (S N k)) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J),
      ∀ j ≤ n, j % 2 = 0 → ‖iteratedDeriv j (B N k) 0‖ ≤ C * N^(-a) := by
  obtain ⟨D, N₀, hD, hN₀, hodd⟩ := odd J hJ (a+s) (by linarith)
  refine ⟨(2:ℝ)^n * P * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, analytic] with N hN h
  intro k hk j hj hev
  have hp : 0 < N := zero_lt_one.trans_le (hN₀.trans hN)
  obtain ⟨hpoly, hall⟩ := h k hk
  obtain ⟨hf, hg, link⟩ := hall j hj
  have bound : ‖iteratedDeriv j (B N k) 0‖ ≤
      (2:ℝ)^j * ((P*N^s) * (D*N^(-(a+s)))) := by
    refine hs_leibniz ideal j hev hf hg link (by positivity) ?_ ?_
    · exact fun i hi => hpoly i (by omega)
    · intro i hi ho
      exact hodd N hN k hk i (by omega) (by omega) ho
  refine bound.trans ?_
  calc
    _ ≤ (2:ℝ)^n * ((P*N^s) * (D*N^(-(a+s)))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
        (by positivity)
    _ = (2:ℝ)^n * P * D * (N^s * N^(-(a+s))) := by ring
    _ = _ := by rw [← Real.rpow_add hp, show s + -(a+s) = -a by ring]

end Mixed

/-- The remaining smoothness and relative-path assumptions for lines
2503–2509. These are distinct from the top derivative and even-jet bounds. -/
def Evolution (B : ℝ → H) (n : ℕ) (a k α e : ℝ) : Prop :=
  (∀ j ≤ n+1, ∀ t ∈ Icc (-a) a, ContDiffAt ℝ j B t) ∧
    ∃ D D' : ℝ → H, ContinuousOn D (Icc 0 a) ∧ D 0 = 0 ∧
      (∀ t ∈ Ico 0 a, HasDerivWithinAt D (D' t) (Ici t) t) ∧
      (∀ t ∈ Ico 0 a, ‖D' t‖ ≤ ‖B t + B (-t)‖) ∧
      0 ≤ e ∧ e ≤ α * k^(-(1/2 : ℝ)) * ‖D a‖

section RelativePath

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]
    [StarRing A] [StarModule ℝ A] [ContinuousStar A] {ι : H →L[ℝ] A}

/-- Obtain a right multiplier on the HS ideal from the two estimates
for products involving adjoints. The identity is used in A only. -/
theorem ideal_right_mul (ideal : IdealBounds ι) (v : H) (y : A) (hy : ‖y‖ ≤ 1) :
    ∃ w, ι w = ι v * y ∧ ‖w‖ ≤ ‖v‖ := by
  obtain ⟨u, hu, hnu⟩ := ideal.left v 1
  rw [mul_one] at hu
  rw [norm_one, one_mul] at hnu
  obtain ⟨w, hw, hnw⟩ := ideal.left u y
  rw [hu, star_star] at hw
  exact ⟨w, hw, hnw.trans ((mul_le_of_le_one_left (norm_nonneg _) hy).trans hnu)⟩

/-- Lines 2503–2509. Derive the speed and the endpoint estimate in
Evolution from a differentiable lift of the relative displacement,
unitarity and the HS inclusion. Differentiability is required in the
stronger HS norm. No derivative estimate on the relative path is assumed.
The ambient identities are local near the closed parameter interval. -/
theorem evolution_of_unitaries (ideal : IdealBounds ι)
    {S : ℝ → A} {B D : ℝ → H} {n : ℕ} {a k α e : ℝ} (ha : 0 < a)
    (hα : 0 ≤ α) (hk : 0 < k)
    (hs : ∀ j ≤ n+1, ∀ t ∈ Icc (-a) a, ContDiffAt ℝ j B t)
    (hS : ∀ t ∈ Icc (-a) a, DifferentiableAt ℝ S t ∧
      ι (B t) = star (S t) * deriv S t ∧ ‖S t‖ ≤ 1 ∧ ‖star (S t)‖ ≤ 1 ∧
      S t * star (S t) = 1 ∧ ∀ᶠ x in 𝓝 t, star (S x) * S x = 1)
    (hd : ∀ t ∈ Icc 0 a, DifferentiableAt ℝ D t ∧
      ∀ᶠ x in 𝓝 t, ι (D x) = S x * star (S (-x)) - 1)
    (eformula : ∃ w : H, ι w = S a - S (-a) ∧ e = α * k^(-(1/2:ℝ)) * ‖w‖) :
    Evolution B n a k α e := by
  have h0 : D 0 = 0 := by
    apply ideal.injective
    have h := (hd 0 ⟨le_rfl, ha.le⟩).2.self_of_nhds
    have hu := (hS 0 ⟨by linarith, ha.le⟩).2.2.2.2.1
    rw [neg_zero, hu, sub_self] at h
    exact h.trans (map_zero ι).symm
  refine ⟨hs, D, deriv D, fun t ht => (hd t ht).1.continuousAt.continuousWithinAt,
    h0, fun t ht => (hd t ⟨ht.1, ht.2.le⟩).1.hasDerivAt.hasDerivWithinAt, ?_, ?_⟩
  · intro t ht
    obtain ⟨hp, hbp, _, hpn, hup, _⟩ := hS t ⟨by linarith [ht.1], ht.2.le⟩
    obtain ⟨hm, hbm, _, hmn, hum, hunit⟩ := hS (-t) ⟨neg_le_neg ht.2.le, by linarith [ht.1]⟩
    obtain ⟨hdd, he⟩ := hd t ⟨ht.1, ht.2.le⟩
    have hrel := (relative_derivative hp.hasDerivAt hm.hasDerivAt hunit hup hum).sub_const (1:A)
    have hinc : HasDerivAt (fun x => ι (D x)) (ι (deriv D t)) t :=
      ι.hasFDerivAt.comp_hasDerivAt t hdd.hasDerivAt
    have hdiff := hinc.unique (hrel.congr_of_eventuallyEq he)
    obtain ⟨u, hu, hnu⟩ := ideal.right (star (S t)) (B t + B (-t))
    rw [star_star, map_add, hbp, hbm] at hu
    obtain ⟨w, hw, hnw⟩ := ideal_right_mul ideal u (star (S (-t))) hmn
    rw [hu] at hw
    rw [ideal.injective (hdiff.trans hw.symm)]
    exact hnw.trans (hnu.trans (mul_le_of_le_one_left (norm_nonneg _) hpn))
  · obtain ⟨w, hw, he⟩ := eformula
    obtain ⟨_, _, hm, _, _, hu⟩ := hS (-a) ⟨le_rfl, by linarith⟩
    obtain ⟨v, hv, hnv⟩ := ideal_right_mul ideal (D a) (S (-a)) hm
    have heq := (hd a ⟨ha.le, le_rfl⟩).2.self_of_nhds
    rw [heq, sub_mul, mul_assoc, hu.self_of_nhds, mul_one, one_mul] at hv
    rw [he, ideal.injective (hw.trans hv.symm)]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left hnv (by positivity)⟩

/-- It suffices to lift S−I to a differentiable family V in the ideal.
The relative displacement is then constructed as (V(t)−V(−t)) S(−t)*.
In particular, one never assumes S(t) itself to be Hilbert–Schmidt.
The bounded right action acts on H by multiplication in A. -/
theorem evolution_of_scattering_lift (ideal : IdealBounds ι)
    (rightAct : A →L[ℝ] H →L[ℝ] H)
    (action : ∀ x v, ι (rightAct x v) = ι v * x)
    {S : ℝ → A} {B V : ℝ → H} {n : ℕ} {a k α e : ℝ} (ha : 0 < a)
    (hα : 0 ≤ α) (hk : 0 < k)
    (hs : ∀ j ≤ n+1, ∀ t ∈ Icc (-a) a, ContDiffAt ℝ j B t)
    (hv : ∀ t ∈ Icc (-a) a, DifferentiableAt ℝ V t ∧
      ∀ᶠ x in 𝓝 t, ι (V x) = S x - 1 ∧ S x * star (S x) = 1 ∧ star (S x) * S x = 1)
    (hb : ∀ t ∈ Icc (-a) a, ι (B t) = star (S t) * deriv S t ∧
      ‖S t‖ ≤ 1 ∧ ‖star (S t)‖ ≤ 1)
    (he : e = α * k^(-(1/2:ℝ)) * ‖V a - V (-a)‖) :
    Evolution B n a k α e := by
  let D : ℝ → H := fun t => rightAct (star (S (-t))) (V t - V (-t))
  have cancel (x y : A) : x - 1 - (y - 1) = x - y := by abel
  have hS (t : ℝ) (ht : t ∈ Icc (-a) a) : DifferentiableAt ℝ S t := by
    have h : DifferentiableAt ℝ (fun x => ι (V x) + 1) t :=
      (ι.differentiableAt.comp t (hv t ht).1).add_const _
    apply h.congr_of_eventuallyEq
    filter_upwards [(hv t ht).2] with x hx
    exact (sub_add_cancel (S x) (1:A)).symm.trans (congrArg (· + 1) hx.1.symm)
  apply evolution_of_unitaries (S := S) (D := D) ideal ha hα hk hs
  · intro t ht
    obtain ⟨hgen, hnorm, hstar⟩ := hb t ht
    exact ⟨hS t ht, hgen, hnorm, hstar, (hv t ht).2.self_of_nhds.2.1,
      (hv t ht).2.mono fun _ h => h.2.2⟩
  · intro t ht
    have hp : t ∈ Icc (-a) a := ⟨by linarith [ht.1], ht.2⟩
    have hm : -t ∈ Icc (-a) a := ⟨neg_le_neg ht.2, by linarith [ht.1]⟩
    have hneg : DifferentiableAt ℝ (fun x : ℝ => -x) t := differentiableAt_id.neg
    constructor
    · have hstar : DifferentiableAt ℝ (fun x : ℝ => star (S (-x))) t :=
        ((hS _ hm).comp t hneg).star
      exact (rightAct.differentiableAt.comp t hstar).clm_apply
        ((hv t hp).1.sub ((hv _ hm).1.comp t hneg))
    · filter_upwards [(hv t hp).2, hneg.continuousAt.eventually (hv (-t) hm).2] with x hx hmx
      change ι (V (-x)) = S (-x) - 1 ∧ S (-x) * star (S (-x)) = 1 ∧
        star (S (-x)) * S (-x) = 1 at hmx
      unfold D
      rw [action, map_sub, hx.1, hmx.1, cancel, sub_mul, hmx.2.1]
  · refine ⟨V a - V (-a), ?_, he⟩
    have hp := (hv a ⟨by linarith, le_rfl⟩).2.self_of_nhds.1
    have hm := (hv (-a) ⟨le_rfl, by linarith⟩).2.self_of_nhds.1
    rw [map_sub, hp, hm, cancel]

end RelativePath

/-- Combine Taylor, the integrated relative path and the far-field normalization.
The order n = 2R-1 gives a^(2R+1). -/
theorem response_of_jets {B : ℝ → H} {n L : ℕ} {a k α e ε C N : ℝ}
    (path : Evolution B n a k α e)
    (hk : 1 ≤ k) (hN : 0 ≤ N) (ha : 0 < a) (ha' : a ≤ 1)
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hjets : ∀ j ≤ n, j % 2 = 0 → ‖iteratedDeriv j B 0‖ ≤ ε)
    (htop : ∀ t ∈ Icc (-a) a, ‖iteratedDeriv (n+1) B t‖ ≤ C * k^(3/2 : ℝ) * N^L) :
    0 ≤ e ∧ e ≤ (2*α * (↑(n+1 : ℕ) : ℝ)) * ε + 2*α*C * k * a^(n+2) * N^L := by
  obtain ⟨hs, D, D', hc, hD, hd, speed, he, hdata⟩ := path
  have hk0 := zero_lt_one.trans_le hk
  have hM : 0 ≤ C * k^(3/2 : ℝ) * N^L := by positivity
  have hz := relative_remainder B D D' n ha ha' hε hM hs hjets htop hc hD hd speed
  exact ⟨he, far_field_remainder n L hk hN ha.le ha' hα hC hε hdata hz⟩

/-- Lines 2590–2614. The loss L is chosen *before* the bandwidth J and
target decay A. The uniform even-jet estimate has exactly the form obtained
from jets_from_odd. The band estimate and amplitude are not assumed. -/
theorem window_from_generator {X : Type*} {kMin : ℝ} {B : ℝ → ℝ → ℝ → H}
    (growth : GeneratorGrowthGoal kMin B)
    (n : ℕ) {r : ℝ} (hr : 2 ≤ r) (hm : (↑(n+2 : ℕ) : ℝ) = 2*r^2+1)
    (gap : X → ℝ) (err : X → ℝ → ℝ) :
    ∃ L : ℕ, ∀ (J : ℕ) (A α c : ℝ), 4*r^2 < (J:ℝ) → 4*(L:ℝ) < J →
      2*(J:ℝ)*r < A → 0 ≤ α → 0 ≤ c →
      (∃ E : ℝ, 0 < E ∧ ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J),
        ∀ j ≤ n, j % 2 = 0 → ‖iteratedDeriv j (B N k) 0‖ ≤ E * N^(-A)) →
      ∀ (pair : ℕ → X) (a : ℝ → ℝ),
      (∀ᶠ K : ℝ in atTop,
        let U := (⌈K⌉₊ : ℝ)
        let N := U ^ (1/(J:ℝ))
        gap (pair ⌈K⌉₊) = U^(-(1/r)) ∧ 0 < a K ∧ a K ≤ c * U^(-(1/r)) ∧
        a K ≤ (N^3)⁻¹ ∧ ∀ k ∈ Icc (N^2) (N^J),
          Evolution (B N k) n (a K) k α (err (pair ⌈K⌉₊) k)) →
      ∀ᶠ K : ℝ in atTop,
        let N := (⌈K⌉₊ : ℝ) ^ (1/(J:ℝ))
        FixedWindow gap err (pair ⌈K⌉₊) K N r ∧ N^2 ≤ K^(1/r^2 : ℝ) := by
  obtain ⟨L, C, N₀, hC, hN₀, hg⟩ := growth (n+1)
  refine ⟨L, ?_⟩
  intro J A α c hJ hL hA hα hc jets pair a setup
  obtain ⟨E, hE, hjets⟩ := jets
  have hJ0 : 0 < (J:ℝ) := by nlinarith
  have ht : Tendsto (fun K : ℝ => (⌈K⌉₊ : ℝ) ^ (1/(J:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0:ℝ) < 1/(J:ℝ))).comp
      (tendsto_atTop_mono (fun K : ℝ => Nat.le_ceil K) tendsto_id)
  refine build_fixed_window gap err pair a (n+2) L
    (C := (2*α*(↑(n+1 : ℕ):ℝ))*E) (D := 2*α*C)
    hr hm hJ hL hA hc (by positivity) ?_
  filter_upwards [setup, ht.eventually hjets, ht.eventually (eventually_ge_atTop N₀),
    ht.eventually (eventually_ge_atTop kMin)] with K h hj hN hkMin
  let N := (⌈K⌉₊ : ℝ) ^ (1/(J:ℝ))
  have hN1 : 1 ≤ N := hN₀.trans hN
  have hN0 : 0 < N := zero_lt_one.trans_le hN1
  obtain ⟨hgap, ha, hc', haN, hpath⟩ := h
  have ha1 : a K ≤ 1 := by
    refine haN.trans ?_
    rw [inv_eq_one_div]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ hN1)
  refine ⟨hgap, ha.le, hc', ?_⟩
  intro k hk
  have hk' : k ∈ Icc (N^2) (N^J) := by
    change k ∈ Icc (N^2) (N^(J:ℝ)) at hk
    rwa [Real.rpow_natCast] at hk
  have hkN : N ≤ k := (show N ≤ N^2 by nlinarith).trans hk'.1
  have hk1 := hN1.trans hkN
  have hk0 := zero_lt_one.trans_le hk1
  have top : ∀ b ∈ Icc (-(a K)) (a K),
      ‖iteratedDeriv (n+1) (B N k) b‖ ≤ C * k^(3/2 : ℝ) * N^L := by
    intro b hb
    exact hg N hN k (max_le hk1 (le_trans hkMin hkN)) b ((abs_le.mpr hb).trans haN)
  obtain ⟨hpos, he⟩ := response_of_jets (hpath k hk') hk1 hN0.le ha ha1 hα hC.le
    (show 0 ≤ E * N^(-A) by positivity) (hj k hk') top
  exact ⟨hpos, he.trans_eq (by ring)⟩

/-- A complete conditional path from the odd variations and generator
bounds to the fixed-order estimate (2611–2614). The hypotheses identify
the operator and HS derivatives and the measured relative path. The
normalization and the small-amplitude constraint are derived, and J is
chosen only after the loss L is known. -/
theorem window_from_variations {X A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [StarModule ℝ A] [ContinuousStar A] {ι : H →L[ℝ] A}
    (ideal : IdealBounds ι) {kMin : ℝ} {B : ℝ → ℝ → ℝ → H}
    {S : ℝ → ℝ → ℝ → A} {R n : ℕ} {r : ℝ}
    (odd : OddVariationsGoal R S ι) (growth : GeneratorGrowthGoal kMin B)
    (hn : n+1 = 2*R) (hr : 2 ≤ r) (hR : r^2 = (R:ℝ))
    (gap : X → ℝ) (err : X → ℝ → ℝ) :
    ∃ L : ℕ, ∀ (J : ℕ) (α : ℝ), 3 ≤ J → 4*r^2 < (J:ℝ) → 4*(L:ℝ) < J → 0 ≤ α →
      (∃ P s : ℝ, 0 < P ∧ 0 ≤ s ∧ ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J),
        (∀ i ≤ 2*R, ‖iteratedDeriv i (S N k) 0‖ ≤ P * N^s) ∧
        ∀ j ≤ n, ContDiffAt ℝ j (fun b => star (S N k b)) 0 ∧
          ContDiffAt ℝ j (deriv (S N k)) 0 ∧
          ι (iteratedDeriv j (B N k) 0) =
            iteratedDeriv j ((fun b => star (S N k b)) * deriv (S N k)) 0) →
      ∀ (pair : ℕ → X) (Q : ℝ → ℝ) (q : ℝ), 0 < q →
      (∀ᶠ K : ℝ in atTop,
        let U := (⌈K⌉₊ : ℝ)
        let N := U ^ (1/(J:ℝ))
        let a := U^(-(1/r))/(2*Q N)
        q ≤ Q N ∧ gap (pair ⌈K⌉₊) = 2*a*Q N ∧
        (0 < a → a ≤ (N^3)⁻¹ → ∀ k ∈ Icc (N^2) (N^J),
          Evolution (B N k) n a k α (err (pair ⌈K⌉₊) k))) →
      ∀ᶠ K : ℝ in atTop,
        let N := (⌈K⌉₊ : ℝ) ^ (1/(J:ℝ))
        FixedWindow gap err (pair ⌈K⌉₊) K N r ∧ N^2 ≤ K^(1/r^2 : ℝ) := by
  have hm : (↑(n+2 : ℕ) : ℝ) = 2*r^2+1 := by
    rw [hR, show n+2 = 2*R+1 by omega]
    push_cast <;> ring
  obtain ⟨L, hwindow⟩ := window_from_generator growth n hr hm gap err
  refine ⟨L, ?_⟩
  intro J α hJ hJr hL hα analytic pair Q q hq setup
  obtain ⟨P, s, hP, hs, ha⟩ := analytic
  let a := 2*(J:ℝ)*r+1
  have hra : 0 < r := by linarith
  have hJa : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hap : 0 < a := by unfold a; positivity
  have ha' : 2*(J:ℝ)*r < a := by unfold a; linarith
  have jets := jets_from_odd (B := B) ideal hn hJ hap hs hP odd ha
  let c := 1/(2*q)
  let amplitude := fun K : ℝ =>
    (⌈K⌉₊ : ℝ)^(-(1/r)) / (2 * Q ((⌈K⌉₊ : ℝ)^(1/(J:ℝ))))
  have hc : 0 ≤ c := by unfold c; positivity
  have h3 : (↑(3 : ℕ):ℝ)/(J:ℝ) < 1/r := by
    simpa only [Nat.cast_ofNat] using (parameter_gaps hr hJr hL ha').1
  refine hwindow J a α c hJr hL ha' hα hc jets pair amplitude ?_
  filter_upwards [setup, eventually_gt_atTop (0:ℝ),
    vanishing_power 3 c h3 zero_lt_one] with K h hk hv
  let U := (⌈K⌉₊ : ℝ)
  let N := U^(1/(J:ℝ))
  have hU : 0 < U := hk.trans_le (Nat.le_ceil K)
  have hN : 0 < N := Real.rpow_pos_of_pos hU _
  obtain ⟨hQ, hgap, hpath⟩ := h
  have hQp : 0 < Q N := hq.trans_le hQ
  have ha0 : 0 < amplitude K := by
    change 0 < U^(-(1/r))/(2*Q N)
    positivity
  have hsmall : amplitude K ≤ c * U^(-(1/r)) := by
    change U^(-(1/r))/(2*Q N) ≤ 1/(2*q) * U^(-(1/r))
    rw [show 1/(2*q) * U^(-(1/r)) = U^(-(1/r))/(2*q) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hQ (by norm_num))
  have hbound : amplitude K ≤ (N^3)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ N^3)).trans hv
  refine ⟨?_, ha0, hsmall, hbound, hpath ha0 hbound⟩
  change gap (pair ⌈K⌉₊) = 2 * (U^(-(1/r))/(2*Q N)) * Q N at hgap
  rw [hgap]
  field_simp <;> ring

#print axioms generator_from_transport
#print axioms hs_leibniz
#print axioms jets_from_odd
#print axioms ideal_right_mul
#print axioms evolution_of_unitaries
#print axioms evolution_of_scattering_lift
#print axioms response_of_jets
#print axioms window_from_generator
#print axioms window_from_variations

end Helmholtz.Instability

end
