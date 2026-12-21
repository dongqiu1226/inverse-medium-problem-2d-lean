import InxPrincipal

/-!
TeX 2351–2355. Lift the reduced symbol equation to the operator
commutator. Y denotes hD_y, M multiplication by μ, W by μ⁻¹ and H
by h. The only shifted differentiation rule requested is first order.
-/
noncomputable section

namespace Helmholtz.Instability.OffAxis
variable {S I E : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup E] [Module ℂ E]
  {p : Jets S I} {J l : ℕ} {c R : ℝ} {D : ℕ} {a : ℤ}
  {L : Submodule ℂ (Op E)} {Z : ℤ → Op E} {P M W Y H : Op E} {X : Submodule ℂ E}
  {T U : Action S} {Q : Family S →+ Op E}

structure PhaseDifferentiation (P Y M W : Op E) (Z : ℤ → Op E) : Prop where
  vertical : ∀ a : ℤ, ∀ x, Y (Z a x) = Z a (Y x + (a:ℂ) • M x)
  horizontal : ∀ a : ℤ, ∀ x, (P-Y*Y) (Z a x) = Z a ((P-Y*Y) x)
  commute : ∀ x, Y (M x) = M (Y x)
  inverse : ∀ x, M (W x) = x
  scalar : ∀ x, P (W x) = W (P x)

theorem phase_bracket (h : PhaseDifferentiation P Y M W Z) (a : ℤ) (y : E) :
    bracket P (Z a) (W y) =
      Z a (((2*(a:ℝ):ℝ):ℂ) • Y y + (((a:ℝ)^2:ℝ):ℂ) • M y) := by
  have hm : M (Y (W y)) = Y y := by rw [← h.commute,h.inverse]
  have he' : Y (Y (Z a (W y))) =
      Z a (Y (Y (W y)) + (a:ℂ) • Y y +
        ((a:ℂ) • Y y + ((a:ℂ)*(a:ℂ)) • M y)) := by
    rw [h.vertical,h.vertical,h.inverse]
    congr 1
    rw [map_add,map_smul,map_add,hm,map_smul,smul_add,smul_smul]
  have he := h.horizontal a (W y)
  rw [LinearMap.sub_apply,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    he'] at he
  rw [bracket,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply]
  push_cast
  rw [two_mul,add_smul,pow_two]
  simp only [map_sub,map_add,map_smul] at he ⊢
  calc
    _ = (P (Z a (W y)) -
          (Z a (Y (Y (W y))) + (a:ℂ) • Z a (Y y) +
            ((a:ℂ) • Z a (Y y) + ((a:ℂ)*(a:ℂ)) • Z a (M y)))) -
          (Z a (P (W y)) - Z a (Y (Y (W y)))) +
          (((a:ℂ) • Z a (Y y) + (a:ℂ) • Z a (Y y)) +
            ((a:ℂ)*(a:ℂ)) • Z a (M y)) := by abel
    _ = _ := by rw [he,sub_self,zero_add]

/-- Independent left-calculus rules. The classes L and X must still
be instantiated with localized operators and off-axis fields. U is
the unscaled first commutator divided by h. Its fixed seminorm loss
is allowed. No inverse for a commutator is part of these data. -/
structure LeftRules (hp : Chart p c R) (J : ℕ) (L : Submodule ℂ (Op E))
    (P M W Y H : Op E) (X : Submodule ℂ E) (T U : Action S)
    (Q : Family S →+ Op E) : Prop where
  dy : Tame p J T
  comm : Tame p J U
  linear : ∀ r : ℝ, ∀ f, Q (r • f) = (r:ℂ) • Q f
  rapid : ∀ f, Negligible p J f → Q f = 0
  images : ∀ l f, Grade p J l 0 f → Q f ∈ L
  chart : ∀ A ∈ L, ∃ l f, Grade p J l 0 f ∧ ∀ x ∈ X, A x = Q f x
  small : ∀ l f, Grade p J l 0 f → Q (smallH f) = H * Q f
  scale : ∀ l f, Grade p J l 0 f → Q (scaleSymbol shift f) = M * Q f
  unscale : ∀ l f, Grade p J l 0 f → Q (restore f) = W * Q f
  derivative : ∀ l f, Grade p J l 0 f → ∀ x ∈ X,
    Y (Q f x) = Q (etaMult hp f) x + H (Q (T f) x)
  bracket_rule : ∀ l f, Grade p J l 0 f → ∀ x ∈ X, bracket P (Q f) x = H (Q (U f) x)

theorem bracket_product (P A B : Op E) (x : E) :
    bracket P (A*B) x = bracket P A (B x) + A (bracket P B x) := by
  simp [bracket,map_sub]
  <;> abel

theorem commutes_scale (h : PhaseDifferentiation P Y M W Z) (A : Op E) (x : E) :
    bracket P (W*A) x = W (bracket P A x) := by
  simp [bracket,h.scalar,map_sub]

variable {hp : Chart p c R}

theorem operator_equation (law : LeftRules hp J L P M W Y H X T U Q)
    (phase : PhaseDifferentiation P Y M W Z) (hc : 0 < c) (hJ : 0 < J) (ha : a ≠ 0)
    {f : Family S} (hf : Grade p J l 0 f) {x : E} (hx : x ∈ X) :
    bracket P (Z a * Q (restore f)) x =
      Z a (Q ((lead hp a + rest (constTimes (2*(a:ℝ)) T) U) f) x) := by
  have hlead : Q (lead hp a f) = Q (principalPart hp a f) := by
    have he := law.rapid _ (eventually_principal hp hc hJ ha f)
    rw [map_sub] at he
    exact sub_eq_zero.mp he
  have ht := law.dy.stable l 0 f hf
  have hu := law.comm.stable l 0 f hf
  rw [law.unscale l f hf,bracket_product,Module.End.mul_apply,phase_bracket phase,
    commutes_scale phase,law.bracket_rule l f hf x hx,law.derivative l f hf x hx,
    AddMonoidHom.add_apply,map_add Q,hlead,principalPart,rest_split]
  rw [map_add Q,map_add Q,law.linear,law.linear,law.linear,law.scale l f hf,
    law.unscale l _ (small_grade hu),law.small l _ ht,law.small l _ hu]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
    map_add,map_smul,smul_add]
  abel

/-- From ordinary local left-symbol rules to the nonzero mode
solver for each a. The common D limits the required harmonics,
while the reciprocal threshold is selected inside the construction. -/
theorem invertible (law : LeftRules hp J L P M W Y H X T U Q)
    (phase : PhaseDifferentiation P Y M W Z) (hc : 0 < c) (hR : 0 ≤ R) (hJ : 0 < J)
    (D : ℕ) : InvertibleModes L Z P X D := by
  intro a ha _ A hA
  obtain ⟨l,f,hf,hq⟩ := law.chart A hA
  obtain ⟨B,hB,hW,hne⟩ := solve_reduced hp hc hR ha hJ
    (law.dy.stable.times (2*(a:ℝ))) law.comm.stable hf
  have he := law.rapid _ hne
  rw [map_sub] at he
  refine ⟨Q (restore B),law.images _ _ hW,?_⟩
  intro x hx
  rw [operator_equation law phase hc hJ ha hB hx,← sub_eq_zero.mp he,
    Module.End.mul_apply,hq x hx]

#print axioms phase_bracket
#print axioms bracket_product
#print axioms commutes_scale
#print axioms operator_equation
#print axioms invertible

end Helmholtz.Instability.OffAxis
end
