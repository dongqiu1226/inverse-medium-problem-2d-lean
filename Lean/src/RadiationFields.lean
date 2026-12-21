import LocalPerturbation
import Helmholtz.GeneratorScales

/-!
# The angular generator from the free resolvent jump

Class C. Section 6, manuscript cfca6635, lines 2490–2517.
Take V to be the realification of local Hilbert–Schmidt fields and
H that of angular Hilbert–Schmidt operators. The pair map is
(i / (4π)) x* y, and ι is the inclusion in the angular operator algebra A.
The incident field is I. F and Fi are the restricted outgoing and incoming
free inverses scaled by k². The action right is composition on the right.

The free input F−Fi = I (i k²/(4π)) I* is independent of the medium.
No mixed identity for perturbed solutions, scattering isometry or
differentiated scattering matrix occurs in the definition of FreePair.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace Helmholtz.Instability.FirstBorn.Radiation
open GeneratorScales

variable {V H A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]
  {U : Set ℝ} {k b : ℝ}

/-- Normalization is fixed for the entire open parameter interval. -/
def flux (pair : V →L[ℝ] V →L[ℝ] H) (ι : H →L[ℝ] A)
    (k : ℝ) (x y : V) : A := ι ((k^2 : ℝ) • pair x y)

def generator (pair : V →L[ℝ] V →L[ℝ] H) (k : ℝ) (Q : Op V) (v : ℝ → V)
    (t : ℝ) : H := (k^2 : ℝ) • pair (v t) (Q (v t))

/-- Four zeroth-order free-space requirements. No perturbed field occurs.
The adjoint, right-module and skew identities are for the basic pairing. -/
def FreePair (pair : V →L[ℝ] V →L[ℝ] H) (ι : H →L[ℝ] A)
    (k : ℝ) (I : V) (F Fi : Op V) (right : V → A → V) : Prop :=
  (∀ x y, star (ι (pair x y)) = -ι (pair y x)) ∧
  (∀ x y a, ι (pair x (right y a)) = ι (pair x y) * a) ∧
  (∀ x y, pair (F x) y = pair x (Fi y)) ∧
  (∀ y, F y - Fi y = right I (flux pair ι k I y))

variable {pair : V →L[ℝ] V →L[ℝ] H} {ι : H →L[ℝ] A}
  {F Fi M Q : Op V} {I : V} {right : V → A → V}

theorem flux_star (law : FreePair pair ι k I F Fi right) (x y : V) :
    star (flux pair ι k x y) = -flux pair ι k y x := by
  simp only [flux, map_smul, star_smul, star_trivial, law.1, smul_neg]

theorem flux_right (law : FreePair pair ι k I F Fi right) (x y : V) (a : A) :
    flux pair ι k x (right y a) = flux pair ι k x y * a := by
  simp only [flux, map_smul, law.2.1, smul_mul_assoc]

/-- Factor the jump once, before introducing the two media. -/
theorem mixed_source (law : FreePair pair ι k I F Fi right) (x y : V) :
    star (flux pair ι k I x) * flux pair ι k I y =
      flux pair ι k (F x) y - flux pair ι k x (F y) := by
  rw [flux_star law, neg_mul, ← flux_right law, ← law.2.2.2 y]
  simp only [flux, map_sub, smul_sub, law.2.2.1, neg_sub]

theorem mixed_air (law : FreePair pair ι k I F Fi right) (x y : V) :
    star (1 + flux pair ι k I x) * (1 + flux pair ι k I y) =
      1 + flux pair ι k (I + F x) y - flux pair ι k x (I + F y) := by
  rw [star_add, star_one, add_mul, one_mul, mul_add, mul_one,
    mixed_source law, flux_star law]
  simp only [flux, map_add, ContinuousLinearMap.add_apply, smul_add]
  abel

/-- The self-adjoint multiplier M cancels. The remaining real scalar
is the difference of parameters, with no division by either one. -/
theorem contrast_difference (ι : H →L[ℝ] A) (k : ℝ)
    (hM : ∀ x y, pair (M x) y = pair x (M y))
    (hQ : ∀ x y, pair (Q x) y = pair x (Q y))
    (x y : V) (t u : ℝ) :
    flux pair ι k x ((M + u • Q) y) - flux pair ι k ((M + t • Q) x) y =
      (u-t) • flux pair ι k x (Q y) := by
  change flux pair ι k x (M y + u • Q y) - flux pair ι k (M x + t • Q x) y = _
  simp only [flux, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, hM, hQ]
  module

/-- Lines 2491–2503, polarized identity before differentiating. -/
theorem two_media (law : FreePair pair ι k I F Fi right)
    (hM : ∀ x y, pair (M x) y = pair x (M y))
    (hQ : ∀ x y, pair (Q x) y = pair x (Q y))
    {v : ℝ → V} {S : ℝ → A}
    (hf : ∀ t ∈ U, v t = I + F ((M + t • Q) (v t)))
    (hs : ∀ t ∈ U, S t = 1 + flux pair ι k I ((M + t • Q) (v t)))
    (t : ℝ) (ht : t ∈ U) (u : ℝ) (hu : u ∈ U) :
    star (S t) * S u = 1 + (u-t) • flux pair ι k (v t) (Q (v u)) := by
  rw [hs t ht, hs u hu, mixed_air law, ← hf t ht, ← hf u hu, add_sub_assoc,
    contrast_difference ι k hM hQ]

theorem isometry (law : FreePair pair ι k I F Fi right)
    (hM : ∀ x y, pair (M x) y = pair x (M y))
    (hQ : ∀ x y, pair (Q x) y = pair x (Q y))
    {v : ℝ → V} {S : ℝ → A}
    (hf : ∀ t ∈ U, v t = I + F ((M + t • Q) (v t)))
    (hs : ∀ t ∈ U, S t = 1 + flux pair ι k I ((M + t • Q) (v t)))
    (t : ℝ) (ht : t ∈ U) : star (S t) * S t = 1 := by
  simpa only [sub_self, zero_smul, add_zero] using two_media law hM hQ hf hs t ht t ht

/-- The differentiated response is obtained from the volume source.
The angular operator itself is not assumed to be Hilbert–Schmidt. -/
theorem response_diff (pair : V →L[ℝ] V →L[ℝ] H) (ι : H →L[ℝ] A)
    (k : ℝ) (I : V) (M Q : Op V) {v : ℝ → V} {S : ℝ → A}
    (hs : ∀ t ∈ U, S t = 1 + flux pair ι k I ((M + t • Q) (v t)))
    (hU : IsOpen U) (hb : b ∈ U) (hv : DifferentiableAt ℝ v b) :
    DifferentiableAt ℝ S b := by
  let L := ι.comp ((k^2 : ℝ) • pair I)
  have hm := M.hasFDerivAt.comp_hasDerivAt b hv.hasDerivAt
  have hq := Q.hasFDerivAt.comp_hasDerivAt b hv.hasDerivAt
  have hw := hm.add ((hasDerivAt_id' b).smul hq)
  have h := (L.hasFDerivAt.comp_hasDerivAt b hw).const_add (1 : A)
  exact (h.congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hb] with t ht using hs t ht)).differentiableAt

/-- Differentiate only the second medium in the two-point identity.
In particular the term differentiating the field on the right is
multiplied by zero at the base point. -/
theorem generator_identity (law : FreePair pair ι k I F Fi right)
    (hM : ∀ x y, pair (M x) y = pair x (M y))
    (hQ : ∀ x y, pair (Q x) y = pair x (Q y))
    {v : ℝ → V} {S : ℝ → A}
    (hf : ∀ t ∈ U, v t = I + F ((M + t • Q) (v t)))
    (hs : ∀ t ∈ U, S t = 1 + flux pair ι k I ((M + t • Q) (v t)))
    (hU : IsOpen U) (hb : b ∈ U) (hv : DifferentiableAt ℝ v b) :
    ι (generator pair k Q v b) = star (S b) * deriv S b := by
  have hd := response_diff pair ι k I M Q hs hU hb hv
  let L := (ι.comp ((k^2 : ℝ) • pair (v b))).comp Q
  have hq := L.hasFDerivAt.comp_hasDerivAt b hv.hasDerivAt
  have h := (((hasDerivAt_id' b).sub_const b).smul hq).const_add (1 : A)
  have he : (fun t => star (S b) * S t) =ᶠ[𝓝 b]
      (fun t => 1 + (t-b) • flux pair ι k (v b) (Q (v t))) := by
    filter_upwards [hU.mem_nhds hb] with t ht using two_media law hM hQ hf hs b hb t ht
  have hr : HasDerivAt (fun t => 1 + (t-b) • flux pair ι k (v b) (Q (v t)))
      (ι (generator pair k Q v b)) b := by
    simpa only [sub_self, zero_smul, zero_add, one_smul] using! h
  exact (hr.congr_of_eventuallyEq he).unique (hd.hasDerivAt.const_mul (star (S b)))

theorem skew_form (law : FreePair pair ι k I F Fi right)
    (hQ : ∀ x y, pair (Q x) y = pair x (Q y)) (v : ℝ → V) (b : ℝ) :
    star (ι (generator pair k Q v b)) = -ι (generator pair k Q v b) := by
  change star (flux pair ι k (v b) (Q (v b))) = -flux pair ι k (v b) (Q (v b))
  rw [flux_star law]
  simp only [flux, hQ]

/-! ## All finite orders in the Hilbert–Schmidt topology -/

theorem smooth_of_jet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → W} {D ρ : ℝ} {n m : ℕ}
    (hf : Jet U b m ρ D f) (hU : IsOpen U) (hb : b ∈ U) (hn : n < m) :
    ContDiffAt ℝ n f b := by
  have hd (j : ℕ) (hj : j ≤ n) :
      DifferentiableOn ℝ (iteratedDerivWithin j f U) U := by
    intro t ht
    have he : iteratedDerivWithin j f U =ᶠ[𝓝 t] iteratedDeriv j f := by
      filter_upwards [hU.mem_nhds ht] with x hx using iteratedDerivWithin_of_isOpen hU hx
    exact (((hf.diff j (hj.trans_lt hn) t ht).hasDerivAt.congr_of_eventuallyEq
      he).differentiableAt).differentiableWithinAt
  have hon : ContDiffOn ℝ n f U :=
    (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hU.uniqueDiffOn).mpr
      ⟨fun j hj => (hd j hj).continuousOn, fun j hj => hd j hj.le⟩
  exact hon.contDiffAt (hU.mem_nhds hb)

/-- The embedding commutes with all the indicated derivatives.
Differentiability in H is established before applying the embedding. -/
theorem linear_derivative (ι : H →L[ℝ] A) {g : ℝ → H} (j : ℕ)
    (hU : IsOpen U)
    (hd : ∀ i < j, ∀ t ∈ U, DifferentiableAt ℝ (iteratedDeriv i g) t) :
    ∀ t ∈ U, ι (iteratedDeriv j g t) = iteratedDeriv j (fun u => ι (g u)) t := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro t ht
    have hprev := ih (fun i hi => hd i (by omega))
    have he : iteratedDeriv j (fun u => ι (g u)) =ᶠ[𝓝 t]
        (fun u => ι (iteratedDeriv j g u)) := by
      filter_upwards [hU.mem_nhds ht] with u hu using (hprev u hu).symm
    have h := ι.hasFDerivAt.comp_hasDerivAt t (hd j (by omega) t ht).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact (h.congr_of_eventuallyEq he).deriv.symm

theorem generator_jet {v : ℝ → V} {D ρ : ℝ} {m : ℕ}
    (hpair : ∀ x y, ‖pair x y‖ ≤ ‖x‖ * ‖y‖)
    (k : ℝ) (Q : Op V) (hU : IsOpen U) (hb : b ∈ U)
    (hv : Jet U b m ρ D v) :
    Jet U b m ρ (k^2 * (2^m * (D * (‖Q‖*D)))) (generator pair k Q v) := by
  have hq := hv.linear hU hb Q (norm_nonneg _) Q.le_opNorm
  have hp := product_jet pair hpair hU hb hv hq
  let K := (k^2 : ℝ) • ContinuousLinearMap.id ℝ H
  have hk (w : H) : ‖K w‖ ≤ k^2 * ‖w‖ := by
    change ‖(k^2 : ℝ) • w‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact hp.linear hU hb K (sq_nonneg k) hk

/-- This is the jet identification used in InstabilityAssembly.hs_leibniz.
It holds for all j, before imposing parity. -/
theorem derivative_link (law : FreePair pair ι k I F Fi right)
    (hpair : ∀ x y, ‖pair x y‖ ≤ ‖x‖ * ‖y‖)
    (hM : ∀ x y, pair (M x) y = pair x (M y))
    (hQ : ∀ x y, pair (Q x) y = pair x (Q y))
    {v : ℝ → V} {S : ℝ → A}
    (hf : ∀ t ∈ U, v t = I + F ((M + t • Q) (v t)))
    (hs : ∀ t ∈ U, S t = 1 + flux pair ι k I ((M + t • Q) (v t)))
    (hU : IsOpen U) (hb : b ∈ U) {m : ℕ} {ρ D : ℝ} (hv : Jet U b (m+1) ρ D v)
    (j : ℕ) (hj : j ≤ m) :
    ι (iteratedDeriv j (generator pair k Q v) b) =
      iteratedDeriv j ((fun t => star (S t)) * deriv S) b := by
  have hB := generator_jet hpair k Q hU hb hv
  have he : (fun t => ι (generator pair k Q v t)) =ᶠ[𝓝 b]
      ((fun t => star (S t)) * deriv S) := by
    filter_upwards [hU.mem_nhds hb] with t ht using
      generator_identity law hM hQ hf hs hU ht (hv.smooth t ht)
  exact (linear_derivative ι (g := generator pair k Q v) j hU
    (fun i hi => hB.diff i (by omega)) b hb).trans (he.iteratedDeriv_eq j)

theorem response_jet {v : ℝ → V} {S : ℝ → A} {D C : ℝ} {m : ℕ}
    (hpair : ∀ x y, ‖pair x y‖ ≤ ‖x‖ * ‖y‖)
    (hs : ∀ t ∈ U, S t = 1 + flux pair ι k I ((M + t • Q) (v t)))
    (hU : IsOpen U) (hb : b ∈ U) (hv : Jet U b m k (D*k) v)
    (hk : 1 ≤ k) (hC : 0 ≤ C) (hM : ‖M + b • Q‖ ≤ C) (hQ : ‖Q‖ ≤ C)
    (hI : ‖I‖ ≤ C) :
    Jet U b m k (‖(1:A)‖ + ‖ι‖ * (k^2 * C * (2^m * (C * (D*k))))) S := by
  have hw := apply_jet hU hb (affine_jet hQ hM hk hU hb) hv
  let Y := (k^2 : ℝ) • pair I
  have hy (w : V) : ‖Y w‖ ≤ k^2 * C * ‖w‖ := by
    change ‖(k^2 : ℝ) • pair I w‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hpair I w).trans
      (mul_le_mul_of_nonneg_right hI (norm_nonneg _))) (sq_nonneg k)
  have hY := hw.linear hU hb Y (mul_nonneg (sq_nonneg k) hC) hy
  have hA := hY.linear hU hb ι (norm_nonneg _) ι.le_opNorm
  have h₁ := constant_jet (U := U) (b := b) (m := m) (1:A) le_rfl (zero_le_one.trans hk)
  exact (h₁.add hA hU hb).congr hU hb hs

/-- A fixed coefficient, chosen before k and before the derivative index. -/
def jetCost (ι : H →L[ℝ] A) (m : ℕ) (C D : ℝ) : ℝ :=
  ‖(1:A)‖ + ‖ι‖ * (C * (2^m * (C*D)))

theorem polynomial_jet {S : ℝ → A} {C D : ℝ} {m : ℕ}
    (ι : H →L[ℝ] A) (hk : 1 ≤ k) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hs : Jet U b m k (‖(1:A)‖ + ‖ι‖ * (k^2 * C * (2^m * (C * (D*k))))) S)
    (i : ℕ) (hi : i ≤ m) :
    ‖iteratedDeriv i S b‖ ≤ jetCost ι m C D * k^(m+3) := by
  let L := ‖ι‖ * (C * (2^m * (C*D)))
  have hk₀ := zero_le_one.trans hk
  have he : ‖(1:A)‖ + ‖ι‖ * (k^2 * C * (2^m * (C * (D*k)))) =
      ‖(1:A)‖ + L*k^3 := by unfold L; ring
  rw [he] at hs
  have hm : ‖(1:A)‖ + L*k^3 ≤ jetCost ι m C D * k^3 := by
    change ‖(1:A)‖ + L*k^3 ≤ (‖(1:A)‖ + L) * k^3
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hk)) le_rfl
  have hp : 0 ≤ jetCost ι m C D := by unfold jetCost; positivity
  refine (hs.size i hi).trans ((mul_le_mul hm (pow_le_pow_right₀ hk hi)
    (pow_nonneg hk₀ _) (by positivity)).trans_eq ?_)
  rw [pow_add]
  ring

/-- The PDE input is used at just the center b. This theorem supplies
both the analytic interface of InstabilityAssembly and the pointwise
generator required in GeneratorScales. The k-power in the polynomial
bound is used at b=0 only, on the finite k-window. -/
theorem analytic_at_center [CompleteSpace V] [ContinuousStar A]
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (law : FreePair pair ι k I F Fi right)
    (hpair : ∀ x y, ‖pair x y‖ ≤ ‖x‖ * ‖y‖)
    (hM : ∀ x y, pair (M x) y = pair x (M y))
    (hQ : ∀ x y, pair (Q x) y = pair x (Q y))
    (P r : X →ₗ[ℝ] V) (z free : V → X) (G : Op V)
    (hz : ∀ x, P (z x) = x + (M + b • Q) (r (z x)))
    (hu : ∀ w, P w = (M + b • Q) (r w) → w = 0)
    (hr : ∀ x, r (z x) = G x)
    (hf : ∀ x, P (free x) = x) (hf₀ : ∀ w, P w = 0 → w = 0)
    (hF : ∀ x, r (free x) = F x)
    (read : X → H) (hY : ∀ x, read (free x) = (k^2 : ℝ) • pair I x)
    {S : ℝ → A} {O : Set ℝ} (hO : IsOpen O) (hb : b ∈ O)
    (obs : ∀ t ∈ O, ∃ w : X, P w = (M + t • Q) (I + r w) ∧
      S t = 1 + ι (read w))
    {C : ℝ} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (res : ‖G‖ ≤ C*k) (hq : ‖Q‖ ≤ C) (hm : ‖M + b • Q‖ ≤ C)
    (hi : ‖I‖ ≤ C) (m : ℕ) :
    let v := Original.total (Local.localG b G Q) Q M I
    let B := generator pair k Q v
    star (S b) * S b = 1 ∧ ι (B b) = star (S b) * deriv S b ∧
    (∀ i ≤ m, ‖iteratedDeriv i S b‖ ≤ jetCost ι m C (fieldCost m C) * k^(m+3)) ∧
    (∀ j ≤ m, ContDiffAt ℝ j (fun t => star (S t)) b ∧
      ContDiffAt ℝ j (deriv S) b ∧
      ι (iteratedDeriv j B b) = iteratedDeriv j ((fun t => star (S t)) * deriv S) b) := by
  let v := Original.total (Local.localG b G Q) Q M I
  let U := Local.window b G Q ∩ O
  have hU : IsOpen U := (Local.window_open b G Q).inter hO
  have hb' : b ∈ U := ⟨Local.center_mem b G Q, hb⟩
  have hloc (t : ℝ) (ht : t ∈ U) : v t = I + F ((M + t • Q) (v t)) := by
    let y := (M + t • Q) I
    have he := Local.free_identity P r M F z free hz hr hf hf₀ hF t ht.1 y
    calc
      v t = I + F (y + (M + t • Q) (Local.localG b G Q t y)) :=
        congrArg (fun w => I+w) he
      _ = I + F ((M + t • Q) (v t)) := by
        change I + F ((M + t • Q) I + (M + t • Q) (Local.localG b G Q t y)) =
          I + F ((M + t • Q) (I + Local.localG b G Q t y))
        rw [map_add (M + t • Q)]
  have hs (t : ℝ) (ht : t ∈ U) :
      S t = 1 + flux pair ι k I ((M + t • Q) (v t)) :=
    Local.observed_source P r M z free hz hu hr hf hf₀ ht.1 I read
      ((k^2 : ℝ) • pair I) hY ι (S t) 1 (obs t ht.2)
  have alljets (n : ℕ) : Jet U b n k (fieldCost n C * k) v := by
    refine total_jet (Local.localG b G Q) Q M I hC hk hU hb'
      (fun t ht u hu' => Local.local_resolvent b G Q t ht.1 u hu'.1)
      ?_ hq hm hi
    rw [Local.local_at_center]
    exact res
  have hc : 0 ≤ C := zero_le_one.trans hC
  have sr (n : ℕ) := response_jet hpair hs hU hb' (alljets n) hk
    (zero_le_one.trans hC) hm hq hi
  refine ⟨isometry law hM hQ hloc hs b hb',
    generator_identity law hM hQ hloc hs hU hb' ((alljets 1).smooth b hb'),
    polynomial_jet (D := fieldCost m C) ι hk hc (by unfold fieldCost; positivity) (sr m),
    ?_⟩
  intro j hj
  have hsm : ContDiffAt ℝ j S b := smooth_of_jet (sr (m+2)) hU hb' (by omega)
  let adj := (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap
  have hadj : ContDiffAt ℝ j (fun t => star (S t)) b :=
    adj.contDiff.contDiffAt.comp b hsm
  exact ⟨hadj, smooth_of_jet (sr (m+2)).shift hU hb' (by omega),
    derivative_link law hpair hM hQ hloc hs hU hb' (alljets (m+1)) j hj⟩

/-- The polynomial power used in the odd-cancellation window.
This conversion never enters the all-frequency estimate of Lemma 6.3. -/
theorem polynomial_on_band {S : ℝ → A} {N P : ℝ} {m J : ℕ}
    (hp : 0 ≤ P) (hk : 0 ≤ k) (hkN : k ≤ N^J)
    (hpoly : ∀ i ≤ m, ‖iteratedDeriv i S b‖ ≤ P * k^(m+3)) :
    ∀ i ≤ m, ‖iteratedDeriv i S b‖ ≤ P * N^((↑(J*(m+3) : ℕ)) : ℝ) := by
  intro i hi
  rw [Real.rpow_natCast, pow_mul]
  exact (hpoly i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hkN _) hp)


#print axioms flux_star
#print axioms flux_right
#print axioms mixed_source
#print axioms mixed_air
#print axioms contrast_difference
#print axioms two_media
#print axioms isometry
#print axioms response_diff
#print axioms generator_identity
#print axioms skew_form
#print axioms smooth_of_jet
#print axioms linear_derivative
#print axioms generator_jet
#print axioms derivative_link
#print axioms response_jet
#print axioms polynomial_jet
#print axioms analytic_at_center
#print axioms polynomial_on_band

end Helmholtz.Instability.FirstBorn.Radiation
end
