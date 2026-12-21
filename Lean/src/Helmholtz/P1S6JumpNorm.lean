import Helmholtz.P1S6Free
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Section 6, lines 2281–2295, 2574–2578, C. The free jump gives the exact half-power Herglotz bound using only the ordinary free cutoff resolvent estimate. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProduct Real
namespace Helmholtz.Instability.P1HS
variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem gamma_exact : ‖gamma‖ = (4*π)⁻¹ := by
  rw [gamma,norm_div,Complex.norm_I,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

theorem jump_norm {G : Y →L[ℂ] Y} {I : X →L[ℂ] Y} {k : ℝ}
    (hk : 0 < k) (h : G - G† = ((k:ℂ)^2 * gamma) • (I ∘L I†)) :
    k^2 * ‖I‖^2 ≤ 8*π*‖G‖ := by
  have hp := Real.pi_pos
  have ht := norm_adjoint_comp_self (I†)
  rw [adjoint_adjoint,LinearIsometryEquiv.norm_map,← pow_two] at ht
  have he := norm_sub_le G (G†)
  rw [h,norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le,
    gamma_exact,ht,LinearIsometryEquiv.norm_map] at he
  have hd : k^2 * ‖I‖^2 / (4*π) ≤ ‖G‖+‖G‖ := by
    rw [div_eq_mul_inv,mul_right_comm]
    exact he
  exact ((div_le_iff₀ (by positivity : 0 < 4*π)).mp hd).trans_eq (by ring)

theorem jump_decay {G : Y →L[ℂ] Y} {I : X →L[ℂ] Y} {k C : ℝ}
    (hk : 0 < k) (hc : 0 ≤ C) (hg : ‖G‖ ≤ C*k)
    (h : G - G† = ((k:ℂ)^2 * gamma) • (I ∘L I†)) :
    ‖I‖ ≤ Real.sqrt (8*π*C)*k^(-(1/2:ℝ)) := by
  have hh := (jump_norm hk h).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have he : (k^(-(1/2:ℝ)))^2 = k⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hk.le]
    norm_num [Real.rpow_neg_one]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),he]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  exact hh.trans_eq (by field_simp)

variable (b : HilbertBasis ι ℂ X)

theorem complex_left :
    ∃ L : (Y →L[ℂ] Y) →L[ℂ] Columns ι Y →L[ℂ] Columns ι Y,
      (∀ A v, includeHS b (L A v) = A ∘L includeHS b v) ∧
      (∀ A, ‖L A‖ ≤ ‖A‖) := by
  choose op hop hnorm using (left_exists (Y:=Y) (Z:=Y) b)
  let T := LinearMap.mk₂ ℂ op
    (by intros;apply faithful b;simp only [map_add,hop];ext;simp)
    (by intros;apply faithful b;simp only [include_smul,hop];ext;simp)
    (by intros;apply faithful b;simp only [map_add,hop];ext;simp)
    (by intros;apply faithful b;simp only [include_smul,hop];ext;simp)
  refine ⟨T.mkContinuous₂ 1 (by intro A v;rw [one_mul];exact hnorm A v),hop,fun A => ?_⟩
  exact opNorm_le_bound _ (norm_nonneg A) (hnorm A)

def action : (Y →L[ℂ] Y) →L[ℂ] Columns ι Y →L[ℂ] Columns ι Y :=
  Classical.choose (complex_left (Y:=Y) b)

theorem action_eq (A : Y →L[ℂ] Y) (v : Columns ι Y) :
    includeHS b (action b A v) = A ∘L includeHS b v :=
  (Classical.choose_spec (complex_left (Y:=Y) b)).1 A v

theorem action_bound (A : Y →L[ℂ] Y) : ‖action b A‖ ≤ ‖A‖ :=
  (Classical.choose_spec (complex_left (Y:=Y) b)).2 A

theorem action_comp (A B : Y →L[ℂ] Y) :
    action b (A ∘L B) = action b A ∘L action b B := by
  apply ContinuousLinearMap.ext
  intro v
  apply faithful b
  rw [comp_apply,action_eq,action_eq,action_eq]
  rfl

theorem action_adjoint (pair : Columns ι Y →L[ℝ] Columns ι Y →L[ℝ] Columns ι X)
    (hp : ∀ u v, includeHS b (pair u v) = gamma • ((includeHS b u)† ∘L includeHS b v))
    (A : Y →L[ℂ] Y) (u v : Columns ι Y) :
    pair u (action b A v) = pair (action b (A†) u) v := by
  apply faithful b
  rw [hp,hp,action_eq,action_eq,adjoint_comp,adjoint_adjoint]
  rfl

#print axioms complex_left
#print axioms action
#print axioms action_eq
#print axioms action_bound
#print axioms action_comp
#print axioms action_adjoint
#print axioms gamma_exact
#print axioms jump_norm
#print axioms jump_decay

open MeasureTheory Set
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (p : C(Ω,ℂ))

theorem incident_decay (b' : HilbertBasis ι ℂ (Waves arc)) {k C : ℝ}
    (hk : 0 < k) (hc : 0 ≤ C) (hd : DenseRange (embed μ)) {K : Ω → Ω → ℝ}
    (hi : Integrable (Function.uncurry K) (μ.prod μ)) (hs : ∀ x y, K x y = K y x)
    {G : Waves μ →L[ℂ] Waves μ} (hg : Represents μ G (outgoing p k K))
    (hr : ‖G‖ ≤ C*k) :
    ∃ U : Columns ι (Waves μ), includeHS b' U = incident μ p k ∧
      ‖U‖^2 = μ.real univ*(2*π) ∧
      ‖includeHS b' U‖ ≤ Real.sqrt (8*π*C)*k^(-(1/2:ℝ)) := by
  obtain ⟨U,hu,he⟩ := incident_columns μ p k b'
  refine ⟨U,hu,he,?_⟩
  rw [hu]
  exact jump_decay hk hc hr (free_jump μ p k hd hi hs hg)

#print axioms incident_decay
end Helmholtz.Instability.P1HS

