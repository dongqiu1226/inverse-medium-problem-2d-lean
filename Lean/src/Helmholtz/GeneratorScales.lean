import Helmholtz.InstabilityAssembly
import Helmholtz.OriginalInstability

/-!
Lemma 6.3 and Theorem 1.3, manuscript cfca6635, lines 2281–2296 and
2511–2608. Class C. V is the real normed space of Hilbert–Schmidt fields
from the angular space to the local disk. H is the real normed space of
Hilbert–Schmidt operators on angular data. The pairing is i/(4π) u* v.
The fixed local free outgoing inverse and bounded spatial operators act
on V by left composition. No upper bound N^J on k is used here.

This module proves the differentiated estimate from separate undifferentiated
transport identities and bounds on the spatial operators. It does not
construct the transport symbols or assert the missing oscillatory estimates.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Helmholtz.Instability.GeneratorScales
open Original

variable {V H W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set ℝ} {b k A D : ℝ} {m : ℕ} {f : ℝ → V} {g : ℝ → W}

/-- Regularity on a neighborhood and bounds only at the evaluation point.
The rate k=1 is used for exterior operator jets, and k≥1 for field jets. -/
structure Jet (U : Set ℝ) (b : ℝ) (m : ℕ) (k A : ℝ) (f : ℝ → V) : Prop where
  diff : ∀ i < m, ∀ t ∈ U, DifferentiableAt ℝ (iteratedDeriv i f) t
  size : ∀ i ≤ m, ‖iteratedDeriv i f b‖ ≤ A * k^i

theorem Jet.base (hf : Jet U b m k A f) : ‖f b‖ ≤ A := by
  simpa only [iteratedDeriv_zero,pow_zero,mul_one] using hf.size 0 (Nat.zero_le _)

theorem Jet.smaller (hf : Jet U b (m+1) k A f) : Jet U b m k A f :=
  ⟨fun i hi => hf.diff i (by omega), fun i hi => hf.size i (by omega)⟩

theorem Jet.shift (hf : Jet U b (m+1) k A f) : Jet U b m k (A*k) (deriv f) := by
  constructor
  · intro i hi t ht
    rw [← iteratedDeriv_succ']
    exact hf.diff (i+1) (by omega) t ht
  · intro i hi
    rw [← iteratedDeriv_succ', mul_assoc, ← pow_succ']
    exact hf.size (i+1) (by omega)

theorem Jet.increase (hf : Jet U b m k A f) {l E : ℝ}
    (hk : 0 ≤ k) (hkl : k ≤ l) (hA : 0 ≤ A) (hAE : A ≤ E) : Jet U b m l E f := by
  refine ⟨hf.diff, ?_⟩
  intro i hi
  exact (hf.size i hi).trans
    (mul_le_mul hAE (pow_le_pow_left₀ hk hkl i) (pow_nonneg hk _) (hA.trans hAE))

theorem Jet.congr (hf : Jet U b m k A f) (hU : IsOpen U) (hb : b ∈ U)
    {f' : ℝ → V} (he : ∀ t ∈ U, f' t = f t) : Jet U b m k A f' := by
  have aux (t : ℝ) (ht : t ∈ U) : f' =ᶠ[𝓝 t] f := by
    filter_upwards [hU.mem_nhds ht] with u hu using he u hu
  constructor
  · intro i hi t ht
    exact (((hf.diff i hi t ht).hasDerivAt).congr_of_eventuallyEq
      ((aux t ht).iteratedDeriv i)).differentiableAt
  · intro i hi
    rw [(aux b hb).iteratedDeriv_eq i]
    exact hf.size i hi

theorem Jet.step (hbase : ‖f b‖ ≤ A)
    (hd : ∀ t ∈ U, DifferentiableAt ℝ f t)
    (ht : Jet U b m k (A*k) (deriv f)) : Jet U b (m+1) k A f := by
  constructor
  · rintro (_|i) hi
    · simpa only [iteratedDeriv_zero] using hd
    · rw [iteratedDeriv_succ']
      exact ht.diff i (by omega)
  · rintro (_|i) hi
    · simpa only [iteratedDeriv_zero,pow_zero,mul_one] using hbase
    · rw [iteratedDeriv_succ', pow_succ', ← mul_assoc]
      exact ht.size i (by omega)

theorem Jet.orderZero (h : ‖f b‖ ≤ A) : Jet U b 0 k A f := by
  constructor
  · intro i hi
    omega
  · intro i hi
    obtain rfl : i = 0 := by omega
    simpa only [iteratedDeriv_zero,pow_zero,mul_one] using h

theorem Jet.smooth (hf : Jet U b (m+1) k A f) (t : ℝ) (ht : t ∈ U) :
    DifferentiableAt ℝ f t := by
  simpa only [iteratedDeriv_zero] using hf.diff 0 (Nat.zero_lt_succ _) t ht

theorem constant_jet (v : V) (hv : ‖v‖ ≤ A) (hk : 0 ≤ k) :
    Jet U b m k A (fun _ => v) := by
  constructor
  · intro i _ t _
    have he : iteratedDeriv i (fun _ : ℝ => v) = (fun _ => if i = 0 then v else 0) :=
      funext fun _ => iteratedDeriv_const
    rw [he]
    exact differentiableAt_const _
  · intro i _
    have ha := (norm_nonneg _).trans hv
    rw [iteratedDeriv_const]
    split
    · subst i
      simpa using hv
    · rw [norm_zero]
      positivity

theorem Jet.add {v : ℝ → V} (hf : Jet U b m k A f) (hv : Jet U b m k D v)
    (hU : IsOpen U) (hb : b ∈ U) :
    Jet U b m k (A+D) (fun t => f t + v t) := by
  induction m generalizing f v A D with
  | zero => exact Jet.orderZero ((norm_add_le _ _).trans (add_le_add hf.base hv.base))
  | succ m ih =>
    refine Jet.step ((norm_add_le _ _).trans (add_le_add hf.base hv.base))
      (fun t ht => (hf.smooth t ht).add (hv.smooth t ht)) ?_
    rw [add_mul]
    exact (ih hf.shift hv.shift).congr hU hb (fun t ht =>
      ((hf.smooth t ht).hasDerivAt.add (hv.smooth t ht).hasDerivAt).deriv)

theorem Jet.linear (hf : Jet U b m k A f) (hU : IsOpen U) (hb : b ∈ U)
    (L : V →L[ℝ] H) (hd : 0 ≤ D) (hl : ∀ v, ‖L v‖ ≤ D*‖v‖) :
    Jet U b m k (D*A) (fun t => L (f t)) := by
  induction m generalizing f A with
  | zero =>
    exact Jet.orderZero ((hl _).trans (mul_le_mul_of_nonneg_left hf.base hd))
  | succ m ih =>
    have hs (t : ℝ) (ht : t ∈ U) :=
      L.hasFDerivAt.comp_hasDerivAt t (hf.smooth t ht).hasDerivAt
    refine Jet.step ((hl _).trans (mul_le_mul_of_nonneg_left hf.base hd))
      (fun t ht => (hs t ht).differentiableAt) ?_
    rw [mul_assoc]
    exact (ih hf.shift).congr hU hb (fun t ht => (hs t ht).deriv)

/-- Lines 2560–2576. Induction on differentiations gives all ordered
derivative placements with their multiplicities. No differentiated
sandwich identity is required. -/
theorem product_jet (B : V →L[ℝ] W →L[ℝ] H)
    (hB : ∀ v w, ‖B v w‖ ≤ ‖v‖*‖w‖)
    (hU : IsOpen U) (hb : b ∈ U)
    (hf : Jet U b m k A f) (hg : Jet U b m k D g) :
    Jet U b m k (2^m * (A*D)) (fun t => B (f t) (g t)) := by
  induction m generalizing f g A D with
  | zero =>
    rw [pow_zero,one_mul]
    exact Jet.orderZero ((hB _ _).trans (mul_le_mul hf.base hg.base (norm_nonneg _)
      ((norm_nonneg _).trans hf.base)))
  | succ m ih =>
    have hs (t : ℝ) (ht : t ∈ U) :=
      (B.hasFDerivAt.comp_hasDerivAt t (hf.smooth t ht).hasDerivAt).clm_apply
        (hg.smooth t ht).hasDerivAt
    have hz : ‖B (f b) (g b)‖ ≤ A*D :=
      (hB _ _).trans (mul_le_mul hf.base hg.base (norm_nonneg _) ((norm_nonneg _).trans hf.base))
    refine Jet.step (hz.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hz)
      (one_le_pow₀ (by norm_num)))) (fun t ht => (hs t ht).differentiableAt) ?_
    have h₁ := ih hf.shift hg.smaller
    have h₂ := ih hf.smaller hg.shift
    rw [show 2^(m+1)*(A*D)*k = 2^m*((A*k)*D) + 2^m*(A*(D*k)) by ring]
    exact (h₁.add h₂ hU hb).congr hU hb (fun t ht => (hs t ht).deriv)

abbrev Action (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

theorem apply_jet {T : ℝ → Action V} (hU : IsOpen U) (hb : b ∈ U)
    (hT : Jet U b m k A T) (hf : Jet U b m k D f) :
    Jet U b m k (2^m * (A*D)) (fun t => T t (f t)) :=
  product_jet (ContinuousLinearMap.id ℝ (Action V)) (fun L v => L.le_opNorm v)
    hU hb hT hf

/-- Mixed rates cannot be merged by first increasing both to k. The
undifferentiated incident columns must retain rate one after summation. -/
theorem mixed_derivative {u : ℝ → V} {l : ℝ}
    (hU : IsOpen U) (hb : b ∈ U) (hf : Jet U b m k A f) (hu : Jet U b m l D u) :
    iteratedDeriv m (fun t => f t + u t) b =
      iteratedDeriv m f b + iteratedDeriv m u b := by
  induction m generalizing f u A D with
  | zero => simp
  | succ m ih =>
    have he : deriv (fun t => f t + u t) =ᶠ[𝓝 b] (fun t => deriv f t + deriv u t) := by
      filter_upwards [hU.mem_nhds hb] with t ht
      exact ((hf.smooth t ht).hasDerivAt.add (hu.smooth t ht).hasDerivAt).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ',
      he.iteratedDeriv_eq m]
    exact ih hf.shift hu.shift

/-- The source multiplier is affine in the perturbation parameter. -/
theorem affine_jet {Q M : Action V} (hQ : ‖Q‖ ≤ A) (hM : ‖M + b • Q‖ ≤ A)
    (hk : 1 ≤ k) (hU : IsOpen U) (hb : b ∈ U) :
    Jet U b m k A (fun t => M + t • Q) := by
  cases m with
  | zero => exact Jet.orderZero hM
  | succ m =>
    have hs (t : ℝ) : HasDerivAt (fun s : ℝ => M + s • Q) Q t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const Q).const_add M
    refine Jet.step hM (fun t _ => (hs t).differentiableAt) ?_
    have hQ' := hQ.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hQ) hk)
    exact (constant_jet Q hQ' (zero_le_one.trans hk)).congr hU hb
      (fun t _ => (hs t).deriv)

def fieldCost (m : ℕ) (C : ℝ) : ℝ :=
  (m.factorial : ℝ) * (C*C)^m * (C+C*(C*C))

/-- Lines 2286–2296. One constant controls all derivatives up to m.
Only the outgoing inverse identity, its zeroth bound and zeroth
multiplication and incident estimates are used. -/
theorem total_jet (G : ℝ → Action V) (Q M : Action V) (I : V)
    {C : ℝ} (hC : 1 ≤ C) (hk : 1 ≤ k) (hU : IsOpen U) (hb : b ∈ U)
    (hG : ∀ t ∈ U, ∀ s ∈ U, ∀ x, G s x - G t x = (s-t) • G t (Q (G s x)))
    (res : ‖G b‖ ≤ C*k) (hQ : ‖Q‖ ≤ C) (hM : ‖M + b • Q‖ ≤ C) (hI : ‖I‖ ≤ C) :
    Jet U b m k (fieldCost m C * k) (total G Q M I) := by
  have hC₀ := zero_le_one.trans hC
  have hk₀ := zero_le_one.trans hk
  have src : ‖M I + b • Q I‖ ≤ C*C :=
    ((M + b • Q).le_opNorm I).trans (mul_le_mul hM hI (norm_nonneg _) hC₀)
  obtain ⟨hA,hV⟩ := field_identities G Q M I hG
  constructor
  · intro i _ t ht
    have h := (iterate_slope hU hA hV i ht).const_smul (i.factorial : ℝ)
    have he : iteratedDeriv i (total G Q M I) =ᶠ[𝓝 t]
        ((i.factorial : ℝ) • iterateField (interaction G Q) (total G Q M I) i) := by
      filter_upwards [hU.mem_nhds ht] with s hs using field_jet hU hA hV i hs
    exact (h.congr_of_eventuallyEq he).differentiableAt
  · intro i hi
    have h := uniform_field_bound G Q M I hU hG hb hk hC₀ hC₀
      (mul_nonneg hC₀ hC₀) hC₀ res hQ src hI i
    refine h.trans ?_
    have hfac : (i.factorial : ℝ) ≤ (m.factorial : ℝ) :=
      by exact_mod_cast Nat.factorial_le hi
    have hpow := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC hC) hi
    rw [pow_succ', ← mul_assoc]
    unfold fieldCost
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hfac hpow (by positivity) (by positivity))
        (by positivity)) hk₀) (pow_nonneg hk₀ _)

/-- Lines 2569–2573. Let x be the Weyl midpoint, y the intermediate
point and w the source. A diagonal cutoff of radius one puts either
endpoint within 1/2 of x. The incoming sign suffices even without its
strict margin. This argument also applies to the adjoint kernel. -/
theorem phase_separation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y w ζ : E) (hx : 2 ≤ ‖x‖) (hy : ‖x-y‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2)
    (hin : inner ℝ x ζ ≤ 0) :
    1 ≤ ‖y-w‖ ∧ 1/3 ≤ ‖‖y-w‖⁻¹ • (y-w) - ζ‖ := by
  let d := y-w
  have he : ‖x-d‖ ≤ 1 := by
    rw [show x-d = x-y+w by unfold d; abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hd : 1 ≤ ‖d‖ := by
    have ht := norm_add_le (x-d) d
    rw [sub_add_cancel] at ht
    linarith
  have hu : ‖d‖ ≤ ‖x‖+1 := by
    have ht := norm_sub_le x (x-d)
    rw [sub_sub_cancel] at ht
    linarith
  have hi := (real_inner_le_norm x (x-d)).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg x))
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hi
  have hdx : ‖x‖ / 3 ≤ ‖d‖⁻¹ * inner ℝ x d := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by linarith : 0 < ‖d‖)]
    nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg x),
      mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]
  have h := real_inner_le_norm x (‖d‖⁻¹ • d - ζ)
  rw [inner_sub_right,real_inner_smul_right] at h
  refine ⟨hd, le_of_mul_le_mul_left ?_ (by linarith : 0 < ‖x‖)⟩
  change ‖x‖ * (1/3) ≤ ‖x‖ * ‖‖d‖⁻¹ • d - ζ‖
  linarith

/-- Spatial data for a single N,k and transport order. P is evaluated
only on total fields and compactly supported T-images. We make no
bounded-operator assertion for the differential operator P. T absorbs
i/h. Q, G and M are the same operators as in the field identity. -/
structure Spatial (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  I : V
  G : ℝ → Action V
  Q : Action V
  M : Action V
  free : Action V
  cut : Action V
  P : ℝ → V → V
  T : ℝ → Action V
  C₀ : ℝ → Action V
  R : ℝ → Action V
  adjR : ℝ → Action V
  E : ℝ → Action V

namespace Spatial
variable (s : Spatial V)

def field := total s.G s.Q s.M s.I
def source (t : ℝ) := (s.M + t • s.Q) (s.field t)
/-- Restrict the input to the source disk before applying the free inverse. -/
def emit := s.free.comp s.cut
def right (t : ℝ) := s.R t (s.emit (s.source t))
def left (t : ℝ) := s.adjR t (s.emit (s.source t))
def lead (pair : V →L[ℝ] V →L[ℝ] H) (t : ℝ) := pair s.I (s.R t s.I)
def loss (pair : V →L[ℝ] V →L[ℝ] H) (t : ℝ) :=
  pair (s.field t) (s.E t (s.field t)) + pair (s.field t) (s.right t) +
  pair (s.left t) s.I

/-- Lines 2567–2576. The free representation follows by a single
substitution in the outgoing resolvent identity. -/
theorem scattered {t : ℝ}
    (hfree : ∀ x, s.G t x = s.free (x + (s.M + t • s.Q) (s.G t x)))
    (hsupp : ∀ x, s.cut ((s.M + t • s.Q) x) = (s.M + t • s.Q) x) :
    s.field t = s.I + s.emit (s.source t) := by
  let x := s.M s.I + t • s.Q s.I
  have he : s.source t = x + (s.M + t • s.Q) (s.G t x) := by
    change (s.M + t • s.Q) (s.I + s.G t x) = _
    rw [map_add] <;> rfl
  have hc : s.cut (s.source t) = s.source t := hsupp _
  change s.I + s.G t x = _
  rw [emit, ContinuousLinearMap.comp_apply, hc, he]
  exact congrArg (fun w => s.I + w) (hfree x)

/-- Lines 2560–2576. The Green identity eliminates PT, while P V = 0
eliminates both TP and C₀P. Replace the right field first, then the left
one in the remaining term, using the adjoint-side free composition. -/
theorem replace_fields (pair : V →L[ℝ] V →L[ℝ] H) {t : ℝ}
    (hfree : ∀ x, s.G t x = s.free (x + (s.M + t • s.Q) (s.G t x)))
    (hsupp : ∀ x, s.cut ((s.M + t • s.Q) x) = (s.M + t • s.Q) x)
    (pde : s.P t (s.field t) = 0)
    (green : pair (s.field t) (s.P t (s.T t (s.field t))) =
      pair (s.P t (s.field t)) (s.T t (s.field t)))
    (transport : s.Q (s.field t) =
      s.P t (s.T t (s.field t)) - s.T t (s.P t (s.field t)) +
        s.C₀ t (s.P t (s.field t)) + s.R t (s.field t) + s.E t (s.field t))
    (hadj : ∀ u v, pair u (s.R t v) = pair (s.adjR t u) v) :
    pair (s.field t) (s.Q (s.field t)) = s.lead pair t + s.loss pair t := by
  have he := s.scattered hfree hsupp
  have hr : s.R t (s.field t) = s.R t s.I + s.right t := by
    exact (congrArg (s.R t) he).trans (map_add _ _ _)
  have hl : pair (s.field t) (s.R t s.I) =
      pair s.I (s.R t s.I) + pair (s.left t) s.I := by
    rw [he, map_add, ContinuousLinearMap.add_apply, hadj (s.emit _) s.I] <;> rfl
  rw [transport, pde, map_zero, map_zero, sub_zero, add_zero,
    map_add, map_add, green, pde, map_zero, ContinuousLinearMap.zero_apply, zero_add,
    hr, map_add, hl]
  unfold lead loss
  abel

end Spatial

def expense (m : ℕ) (C D : ℝ) : ℝ := ((2:ℝ)^m)^2 * (1 + 2*2^m*C) * D^2

/-- Lines 2561–2576. All three errors are estimates on *single*
spatial operators, not on differentiated measured quadratic forms. -/
theorem loss_jet {s : Spatial V} (pair : V →L[ℝ] V →L[ℝ] H)
    (hpair : ∀ u v, ‖pair u v‖ ≤ ‖u‖ * ‖v‖)
    (hU : IsOpen U) (hb : b ∈ U) {C Z : ℝ} (hZ : 0 ≤ Z) (hk : 1 ≤ k)
    (hV : Jet U b m k (D*k) s.field) (hI : ‖s.I‖ ≤ D*k)
    (hQ : ‖s.Q‖ ≤ C) (hM : ‖s.M + b • s.Q‖ ≤ C)
    (hE : Jet U b m 1 Z s.E)
    (hR : Jet U b m 1 Z (fun t => (s.R t).comp s.emit))
    (hA : Jet U b m 1 Z (fun t => (s.adjR t).comp s.emit)) :
    Jet U b m k (expense m C D * Z * k^2) (s.loss pair) := by
  have hsrc := apply_jet hU hb (affine_jet hQ hM hk hU hb) hV
  have h₁ := product_jet pair hpair hU hb hV
    (apply_jet hU hb (hE.increase zero_le_one hk hZ le_rfl) hV)
  have h₂ := product_jet pair hpair hU hb hV
    (apply_jet hU hb (hR.increase zero_le_one hk hZ le_rfl) hsrc)
  have h₃ := product_jet pair hpair hU hb
    (apply_jet hU hb (hA.increase zero_le_one hk hZ le_rfl) hsrc)
    (constant_jet s.I hI (zero_le_one.trans hk))
  have h := (h₁.add h₂ hU hb).add h₃ hU hb
  let q : ℝ := 2^m
  let X := D*k
  change Jet U b m k (q*(X*(q*(Z*X))) + q*(X*(q*(Z*(q*(C*X))))) +
    q*((q*(Z*(q*(C*X))))*X)) (s.loss pair) at h
  have he : q*(X*(q*(Z*X))) + q*(X*(q*(Z*(q*(C*X))))) +
      q*((q*(Z*(q*(C*X))))*X) = expense m C D * Z * k^2 := by
    unfold q X expense
    ring
  rwa [he] at h

/-- Lines 2577–2582. Only the incident field on the first side uses
the h^(1/2) operator bound. There is no k^m loss on the exterior term. -/
theorem lead_jet {s : Spatial V} (pair : V →L[ℝ] V →L[ℝ] H)
    (hU : IsOpen U) (hb : b ∈ U) {C N : ℝ} {L : ℕ} (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hI : ‖s.I‖ ≤ C)
    (hop : ∀ y, ‖pair s.I y‖ ≤ C * k^(-(1/2:ℝ)) * ‖y‖)
    (hR : Jet U b m 1 (C*N^L) s.R) :
    Jet U b m 1 ((2^m*C^3)*k^(-(1/2:ℝ))*N^L) (s.lead pair) := by
  have h := (apply_jet hU hb hR (constant_jet s.I hI zero_le_one)).linear
    hU hb (pair s.I) (by positivity : 0 ≤ C*k^(-(1/2:ℝ))) hop
  rw [show (2^m*C^3)*k^(-(1/2:ℝ))*N^L =
    (C*k^(-(1/2:ℝ))) * (2^m * (C*N^L*C)) by ring]
  exact h

/-- Algebra of the two independent scales. There is no conversion
of k into a power of N, even for the differentiated loss term. -/
theorem two_scale {C D N : ℝ} (m L : ℕ) (hk : 0 < k) :
    (expense m C D * (C*N^L / k^(m+4)) * k^2) * k^m =
      expense m C D * C * k^(-(2:ℝ)) * N^L := by
  have he : k^(-(2:ℝ)) = (k^2)⁻¹ := by rw [Real.rpow_neg hk.le]; norm_num
  rw [he,pow_add]
  field_simp
  <;> ring

/-- Symmetric appearance of the k² factor, with different derivative
rates on the two summands. -/
theorem mixed_scale {u : ℝ → V} {G : ℝ → V}
    (hU : IsOpen U) (hb : b ∈ U)
    (hf : Jet U b m 1 A f) (hu : Jet U b m k D u)
    (heq : ∀ t ∈ U, G t = (k^2 : ℝ) • (f t + u t)) :
    ‖iteratedDeriv m G b‖ ≤ k^2 * (A + D*k^m) := by
  let T := (k^2 : ℝ) • ContinuousLinearMap.id ℝ V
  have hT (w : V) : ‖T w‖ ≤ k^2 * ‖w‖ := by
    change ‖(k^2 : ℝ) • w‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  have h₁ := hf.linear hU hb T (sq_nonneg _) hT
  have h₂ := hu.linear hU hb T (sq_nonneg _) hT
  have he : G =ᶠ[𝓝 b] (fun t => T (f t) + T (u t)) := by
    filter_upwards [hU.mem_nhds hb] with t ht
    rw [heq t ht, smul_add] <;> rfl
  rw [he.iteratedDeriv_eq m,mixed_derivative hU hb h₁ h₂]
  exact ((norm_add_le _ _).trans (add_le_add (h₁.size m le_rfl) (h₂.size m le_rfl))).trans_eq
    (by rw [one_pow]; ring)

/-- Lines 2511–2583. The transport identity is imposed only at order zero
on an open neighborhood of b. The incoming and adjoint incoming bounds
refer to the compositions with the *free* outgoing inverse. They are
still C obligations. Their cost and threshold precede all N, k, b.
The conclusion plugs into window_from_generator or window_from_variations. -/
theorem growth_from_spatial {B : ℝ → ℝ → ℝ → H} {kMin : ℝ}
    (pair : V →L[ℝ] V →L[ℝ] H) (hpair : ∀ u v, ‖pair u v‖ ≤ ‖u‖ * ‖v‖)
    (data : ∀ m : ℕ, ∃ (L : ℕ) (C N₀ : ℝ), 1 ≤ C ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k : ℝ, max 1 kMin ≤ k → ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      ∃ (s : Spatial V) (U : Set ℝ), IsOpen U ∧ b ∈ U ∧
        ‖s.G b‖ ≤ C*k ∧ ‖s.Q‖ ≤ C ∧ ‖s.M + b • s.Q‖ ≤ C ∧ ‖s.I‖ ≤ C ∧
        (∀ y, ‖pair s.I y‖ ≤ C*k^(-(1/2:ℝ))*‖y‖) ∧
        (∀ t ∈ U, ∀ u ∈ U, ∀ x, s.G u x - s.G t x = (u-t) • s.G t (s.Q (s.G u x))) ∧
        (∀ t ∈ U,
          (∀ x, s.G t x = s.free (x + (s.M + t • s.Q) (s.G t x))) ∧
          (∀ x, s.cut ((s.M + t • s.Q) x) = (s.M + t • s.Q) x) ∧
          B N k t = (k^2 : ℝ) • pair (s.field t) (s.Q (s.field t)) ∧
          s.P t (s.field t) = 0 ∧
          pair (s.field t) (s.P t (s.T t (s.field t))) =
            pair (s.P t (s.field t)) (s.T t (s.field t)) ∧
          s.Q (s.field t) =
            s.P t (s.T t (s.field t)) - s.T t (s.P t (s.field t)) +
              s.C₀ t (s.P t (s.field t)) + s.R t (s.field t) + s.E t (s.field t) ∧
          ∀ u v, pair u (s.R t v) = pair (s.adjR t u) v) ∧
        Jet U b m 1 (C*N^L) s.R ∧
        Jet U b m 1 (C*N^L/k^(m+4)) s.E ∧
        Jet U b m 1 (C*N^L/k^(m+4)) (fun t => (s.R t).comp s.emit) ∧
        Jet U b m 1 (C*N^L/k^(m+4)) (fun t => (s.adjR t).comp s.emit)) :
    GeneratorGrowthGoal kMin B := by
  intro m
  obtain ⟨L,C,N₀,hC,h₀,h⟩ := data m
  let D := C + fieldCost m C
  let W := 2^m*C^3 + expense m C D * C
  have hC' := zero_lt_one.trans_le hC
  have hv : 0 ≤ fieldCost m C := by unfold fieldCost; positivity
  have hx : 0 ≤ expense m C D := by unfold expense; positivity
  have hw : 0 < W := by unfold W; positivity
  refine ⟨L,2*W,N₀,by positivity,h₀,?_⟩
  intro N hN k hk b hb
  obtain ⟨s,U,hU,hb',hG,hQ,hM,hI,hop,hres,hpoint,hR,hE,hr,ha⟩ := h N hN k hk b hb
  have hk₁ := (le_max_left _ _).trans hk
  have hk₀ := zero_lt_one.trans_le hk₁
  have hn := zero_le_one.trans (h₀.trans hN)
  have hv' : Jet U b m k (D*k) s.field :=
    (total_jet (m := m) s.G s.Q s.M s.I hC hk₁ hU hb' hres hG hQ hM hI).increase
      hk₀.le le_rfl (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC'.le) hk₀.le)
  have hi' : ‖s.I‖ ≤ D*k := hI.trans ((le_add_of_nonneg_right hv).trans
    (le_mul_of_one_le_right (add_nonneg hC'.le hv) hk₁))
  have H₁ := lead_jet (s := s) pair hU hb' hk₀.le hC'.le hI hop hR
  have H₂ := loss_jet (s := s) pair hpair hU hb' (by positivity : 0 ≤ C*N^L/k^(m+4))
    hk₁ hv' hi' hQ hM hE hr ha
  have he (t : ℝ) (ht : t ∈ U) :
      B N k t = (k^2 : ℝ) • (s.lead pair t + s.loss pair t) := by
    obtain ⟨hf, hsupp, hg, hp, hgr, htr, had⟩ := hpoint t ht
    rw [hg,s.replace_fields pair hf hsupp hp hgr htr had]
  have hbnd := mixed_scale hU hb' H₁ H₂ he
  rw [two_scale m L hk₀] at hbnd
  apply generator_growth L hk₁ hn hw.le
  refine hbnd.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _))
  · have hl : 2^m*C^3 ≤ W := le_add_of_nonneg_right (mul_nonneg hx hC'.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
      (Real.rpow_nonneg hk₀.le _)) (pow_nonneg hn L)
  · have hl : expense m C D * C ≤ W := le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
      (Real.rpow_nonneg hk₀.le _)) (pow_nonneg hn L)

#print axioms Jet.base
#print axioms Jet.smaller
#print axioms Jet.shift
#print axioms Jet.increase
#print axioms Jet.congr
#print axioms Jet.step
#print axioms Jet.orderZero
#print axioms Jet.smooth
#print axioms constant_jet
#print axioms Jet.add
#print axioms Jet.linear
#print axioms product_jet
#print axioms apply_jet
#print axioms mixed_derivative
#print axioms affine_jet
#print axioms total_jet
#print axioms phase_separation
#print axioms Spatial.scattered
#print axioms Spatial.replace_fields
#print axioms loss_jet
#print axioms lead_jet
#print axioms two_scale
#print axioms mixed_scale
#print axioms growth_from_spatial
end Helmholtz.Instability.GeneratorScales
end
