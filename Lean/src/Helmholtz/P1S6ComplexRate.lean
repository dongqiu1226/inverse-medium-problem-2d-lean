import Helmholtz.P1S6DefectRate

/-! Lemma 6.3, lines 2513–2555. Class C. Rate arithmetic for complex scalars and the full scaled commutator. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
open Complex

variable {r : ℕ} {f g : Regime → F}

omit [NormedSpace ℂ F] in
theorem rate_sub (hf : Rate r f) (hg : Rate r g) : Rate r (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem rate_cmul (hf : Rate r f) (z : ℂ) : Rate r (fun x => z • f x) := by
  obtain ⟨A,C,hA,hC,L,h⟩ := hf
  refine ⟨A,(1+‖z‖)*C,hA,by positivity,L,fun x hx => ?_⟩
  rw [norm_smul,mul_assoc,mul_assoc]
  exact mul_le_mul ((le_add_of_nonneg_left zero_le_one) : ‖z‖ ≤ 1+‖z‖)
    (by rw [← mul_assoc];exact h x hx) (norm_nonneg _) (by positivity)

theorem rate_comm (hf : Rate (r+1) f) (hg : Rate (r+1) g) :
    Rate r (fun x => (I/(x.h:ℂ)) • (f x - g x)) := by
  obtain ⟨A,C,hA,hC,L,h⟩ := rate_sub hf hg
  refine ⟨A,C,hA,hC,L,fun x hx => ?_⟩
  rw [norm_smul,norm_div,norm_I,norm_real,Real.norm_of_nonneg x.hp.le,
    one_div,inv_mul_le_iff₀ x.hp]
  exact (h x hx).trans_eq (by ring)

theorem rate_pow (hf : Rate r f) (m : ℕ) :
    Rate (m+r) (fun x => (x.h:ℂ)^m • f x) := by
  obtain ⟨A,C,hA,hC,L,h⟩ := hf
  refine ⟨A,C,hA,hC,L,fun x hx => ?_⟩
  rw [norm_smul,norm_pow,norm_real,Real.norm_of_nonneg x.hp.le,pow_add]
  exact (mul_le_mul_of_nonneg_left (h x hx) (pow_pos x.hp m).le).trans_eq (by ring)


#print axioms rate_sub
#print axioms rate_cmul
#print axioms rate_comm
#print axioms rate_pow
end Model
end Helmholtz.Instability.P1Flow

