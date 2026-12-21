import Helmholtz.P1S6PhysicalRetreat

/-! Lemma 6.2, lines 2224–2237, 2374–2382. Class C. Projection of the genuine Hamilton equations onto the strip axis. Only pointwise conditions on the medium and the strip edges are used. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))


def InStrip (e d z : E) (a b w : ℝ) :=
  inner ℝ e z ∈ Ioo a b ∧ |inner ℝ d z| < w

structure Channel (e d : E) (a b w c : ℝ) : Prop where
  unit : ‖e‖ = 1
  aperture : 1/2 ≤ c
  small : ∀ z, |fderiv ℝ M.r z e| ≤ 1/100
  flat : ∀ z, InStrip e d z a b w → fderiv ℝ M.r z e = 0
  edge : ∀ z, inner ℝ e z ∈ Ioo a b → |inner ℝ d z| = w → 1 + M.r z < c^2
  patches : ∀ z ∈ tsupport M.χ, InStrip e d z a b w

theorem axis_pos (e : E) (x : E × E) (r : ℝ) :
    HasDerivAt (fun t => inner ℝ e (M.frozen lee 1 0 t x).1)
      (2 * inner ℝ e (M.frozen lee 1 0 r x).2) r := by
  have h := HasDerivAt.inner ℝ (hasDerivAt_const r e) (M.frozen_ode lee 1 0 r x).fst
  simpa only [velocity,real_inner_smul_right,inner_zero_left,add_zero] using h

theorem axis_mom (e : E) (x : E × E) (r : ℝ) :
    HasDerivAt (fun t => inner ℝ e (M.frozen lee 1 0 t x).2)
      (fderiv ℝ M.r (M.frozen lee 1 0 r x).1 e) r := by
  have h := HasDerivAt.inner ℝ (hasDerivAt_const r e) (M.frozen_ode lee 1 0 r x).snd
  simpa only [velocity,zero_smul,add_zero,inner_zero_left,riesz_inner] using h

variable {e d : E} {a b w c : ℝ}

omit [FiniteDimensional ℝ E] in
theorem transverse_edge (hs : M.Channel e d a b w c) {x : E × E} (hx : M.Char x)
    (ha : inner ℝ e x.1 ∈ Ioo a b) (hd : |inner ℝ d x.1| = w) :
    |inner ℝ e x.2| < c := by
  have he := hs.edge x.1 ha hd
  have h₁ := abs_real_inner_le_norm e x.2
  rw [hs.unit,one_mul] at h₁
  refine h₁.trans_lt ?_
  rw [← hx] at he
  exact (sq_lt_sq₀ (norm_nonneg _) (by linarith [hs.aperture] : 0 ≤ c)).mp he


#print axioms InStrip
#print axioms Channel
#print axioms axis_pos
#print axioms axis_mom
#print axioms transverse_edge
end Model
end Helmholtz.Instability.P1Flow

