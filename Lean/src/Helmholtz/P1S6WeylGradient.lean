import Helmholtz.P1S6TransportLaw
import Helmholtz.P1S6WeylHigher

/-! Lemma 6.3, lines 2513–2555. Class C. First-order terms on the physical parameter slice. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E) {N : ℝ}

theorem gradient_index (hn : 1 ≤ N) (b : ℝ) (x : E × E) (v : E) :
    word [(v,(0:E),(0:ℝ))] (M.index N) (pin b x) =
      inner ℝ v (push M.r (M.Q N) b x.1) := by
  let z := fun t : ℝ => x.1 + t • v
  have hz : HasDerivAt z v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x.1
  have h0 : z 0 = x.1 := by simp [z]
  have ha := ((contDiff_infty_iff_fderiv.mp M.sr).1 (z 0)).hasFDerivAt.comp_hasDerivAt 0 hz
  have hd := ((contDiff_infty_iff_fderiv.mp (M.sq N)).1 (z 0)).hasFDerivAt.comp_hasDerivAt 0 hz
  have hh := (ha.const_add 1).add (hd.const_mul b)
  rw [h0] at hh
  have hl := hz.prodMk ((hasDerivAt_const (0:ℝ) x.2).prodMk (hasDerivAt_const (0:ℝ) b))
  have he := ((contDiff_infty_iff_fderiv.mp (M.moderate_index.smooth N hn)).1
    (z 0,x.2,b)).hasFDerivAt.comp_hasDerivAt 0 hl
  rw [h0] at he
  unfold push
  rw [inner_add_right,real_inner_smul_right,riesz_inner,riesz_inner]
  exact he.unique hh

omit [FiniteDimensional ℝ E] in
theorem gradient_kinetic (v : E) (x : Phase E) :
    word [((0:E),v,(0:ℝ))] square x = inner ℝ v ((2:ℝ) • mom x) := by
  rw [kinetic_first,real_inner_smul_right]
  rfl

theorem cp_first (hn : 1 ≤ N) (b : ℝ) (x : E × E) (a : Phase E → ℝ)
    (v : Fin 1 → Fin 2) :
    M.cpTerm e 1 v N a (pin b x) =
      -(inner ℝ (e (v 0)) (push M.r (M.Q N) b x.1) *
        fderiv ℝ a (pin b x) ((0:E),e (v 0),(0:ℝ)) +
        inner ℝ (e (v 0)) ((2:ℝ) • x.2) *
        fderiv ℝ a (pin b x) (e (v 0),(0:E),(0:ℝ))) := by
  unfold cpTerm contraction
  rw [M.pure_position e hn (by norm_num),M.pure_frequency e hn (by norm_num),Pi.neg_apply]
  have hx : coordinateWord e v = [(e (v 0),(0:E),(0:ℝ))] := by simp [coordinateWord]
  have hy : frequencyWord e v = [((0:E),e (v 0),(0:ℝ))] := by simp [frequencyWord]
  rw [hx,hy,M.gradient_index hn,gradient_kinetic]
  have he : mom (pin b x) = x.2 := rfl
  rw [he]
  simp only [word]
  ring

#print axioms gradient_index
#print axioms gradient_kinetic
#print axioms cp_first
end Model
end Helmholtz.Instability.P1Flow

