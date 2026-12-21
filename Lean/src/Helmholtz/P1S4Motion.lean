import Helmholtz.P1S4TubeOps
import Helmholtz.P1S4Evolution

/-! Lemma 4.2, C. The local positive commutator calculation
on physical complex L², with an honest operator residual. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open scoped InnerProduct
namespace Helmholtz.P1S4Moving

def form (A : Op) (u : State) := (inner ℂ u (A u)).re

def gram (A : Op) := A† * A

def drift (G B J : Op) := B + G*J - J*G

variable {A B D E F G J P Q : Op} {ε δ t : ℝ}

theorem form_le (A : Op) (u : State) : form A u ≤ ‖A‖ * ‖u‖^2 := by
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg _)).trans_eq (by ring)))

theorem form_gram (A : Op) (u : State) : form (gram A) u = ‖A u‖^2 := by
  change (inner ℂ u ((A†) (A u))).re = _
  rw [adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change ((‖A u‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem form_local (P F : Op) (u : State) : form (P†*F*P) u = form F (P u) := by
  change (inner ℂ u ((P†) (F (P u)))).re = _
  rw [adjoint_inner_right]
  rfl

structure Residual (D P : Op) (ε δ : ℝ) : Prop where
  decomposition : ∃ F E L : Op, D = P†*F*P + E - L ∧ ‖F‖ ≤ ε ∧ ‖E‖ ≤ δ ∧
    ∀ u, 0 ≤ form L u

theorem Residual.bound (h : Residual D P ε δ) (u : State) :
    form D u ≤ ε * ‖P u‖^2 + δ * ‖u‖^2 := by
  obtain ⟨F,E,L,rfl,hF,hE,hL⟩ := h.decomposition
  have he : form (P†*F*P + E - L) u = form (P†*F*P) u + form E u - form L u := by
    simp only [form,sub_apply,add_apply,inner_sub_right,inner_add_right,Complex.sub_re,Complex.add_re]
  rw [he,form_local]
  exact (sub_le_self _ (hL u)).trans (add_le_add
    ((form_le _ _).trans (mul_le_mul_of_nonneg_right hF (sq_nonneg _)))
    ((form_le _ _).trans (mul_le_mul_of_nonneg_right hE (sq_nonneg _))))

#print axioms form_le
#print axioms form_gram
#print axioms form_local
#print axioms Residual.bound
end Helmholtz.P1S4Moving
end

/-! Lemma 4.2, C. Exact transport of an observable along the
bounded spectral clock. Differentiation is in the real variable,
including the derivative of the Gram operator. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.P1S4Moving

variable {B J Q : Op} {t : ℝ}

theorem jet_apply {G : ℝ → Op} {f : ℝ → State} {v : State}
    (hg : HasDerivAt G B t) (hu : HasDerivAt f v t) :
    HasDerivAt (fun s => G s (f s)) (B (f t) + G t v) t := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ State State ℝ ℝ
  exact (R.hasFDerivAt.comp_hasDerivAt t hg).clm_apply hu

theorem jet_form {G : ℝ → Op} {f : ℝ → State} (hj : J† = -J)
    (hg : HasDerivAt G B t) (hu : HasDerivAt f (J (f t)) t) :
    HasDerivAt (fun s => form (G s) (f s)) (form (drift (G t) B J) (f t)) t := by
  have he : inner ℂ (J (f t)) (G t (f t)) = -inner ℂ (f t) (J (G t (f t))) := by
    rw [← adjoint_inner_right,hj,neg_apply,inner_neg_right]
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu.inner ℂ (jet_apply hg hu))
  rw [he,← inner_neg_right,← inner_add_right,← sub_eq_add_neg] at hd
  exact hd

theorem jet_energy {A : ℝ → Op} {f : ℝ → State} (hj : J† = -J)
    (hg : HasDerivAt (fun s => gram (A s)) B t)
    (hu : HasDerivAt f (J (f t)) t) :
    HasDerivAt (fun s => ‖A s (f s)‖^2) (form (drift (gram (A t)) B J) (f t)) t := by
  simpa only [form_gram] using jet_form hj hg hu

def generator (Q : Op) (a : ℝ) := a • (Complex.I • Q)

def stage (Q : Op) (a s : ℝ) := wave Q (a*s)

theorem generator_adjoint (hq : IsSelfAdjoint Q) (a : ℝ) :
    (generator Q a)† = -(generator Q a) := by
  rw [← star_eq_adjoint,generator,← algebraMap_smul ℂ a,star_smul,star_smul,
    Complex.star_def,Complex.conj_I,show star Q = Q from hq,
    neg_smul,smul_neg]
  simp

theorem stage_jet (Q : Op) (a t : ℝ) : HasDerivAt (stage Q a) (generator Q a * stage Q a t) t := by
  have h : HasDerivAt (fun s => a*s) a t := by simpa using (hasDerivAt_id' t).const_mul a
  simpa only [stage,generator,smul_mul_assoc,Function.comp_def] using!
    (derivative' Q (a*t)).scomp t h

theorem trajectory (Q : Op) (a t : ℝ) (v : State) :
    HasDerivAt (fun s => stage Q a s v) (generator Q a (stage Q a t v)) t := by
  simpa only [map_zero,add_zero,mul_apply] using!
    jet_apply (stage_jet Q a t) (hasDerivAt_const t v)

theorem bounded (hq : IsSelfAdjoint Q) (a s : ℝ) : ‖stage Q a s‖ ≤ 1 :=
  wave_norm hq _

theorem stage_zero (Q : Op) (a : ℝ) : stage Q a 0 = 1 := by
  rw [stage,mul_zero,P1S4Evolution.zero]

theorem stage_add (Q : Op) (a s t : ℝ) : stage Q a (s+t) = stage Q a s * stage Q a t := by
  let _ : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ Op
  simp only [stage,wave,mul_add,add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

#print axioms jet_apply
#print axioms jet_form
#print axioms jet_energy
#print axioms generator_adjoint
#print axioms stage_jet
#print axioms trajectory
#print axioms bounded
#print axioms stage_zero
#print axioms stage_add
end Helmholtz.P1S4Moving
end

/-! Lemma 4.2, C. A static commutator inequality and three
symbol products suffice for a tube. The only generator used
here is the actual bounded clock. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4TubeOps
open scoped InnerProduct
namespace Helmholtz.P1S4Moving

def gap (h : ℝ) := h ^ (1-39/40:ℝ)
def small (h M : ℝ) := gap h ^ (order M)

structure Walls (X Y Q : Op) (a τ h C M : ℝ) where
  A : ℕ → ℝ → Op
  B : ℕ → ℝ → Op
  outer : ∀ t ∈ Icc 0 τ, ‖A 0 t‖ ≤ C
  inside : ‖X - X * A (order M) τ‖ ≤ C*h^M
  outside : ∀ i < order M, ‖A (i+1) 0 * Y‖ ≤ C*small h M
  jet : ∀ i < order M, ∀ t, HasDerivAt (fun s => gram (A (i+1) s)) (B i t) t
  localize : ∀ i < order M, ∀ t ∈ Ioo 0 τ,
    Residual (drift (gram (A (i+1) t)) (B i t) (generator Q a))
      (A i t) (C*gap h) (C*small h M)

variable {X Y Q : Op} {a τ h C M : ℝ}

theorem gap_nonneg (hh : 0 < h) : 0 ≤ gap h := by unfold gap; positivity

theorem small_nonneg (hh : 0 < h) (M : ℝ) : 0 ≤ small h M := pow_nonneg (gap_nonneg hh) _

theorem small_le (hh : 0 < h) (h1 : h ≤ 1) (M : ℝ) : small h M ≤ 1 :=
  pow_le_one₀ (gap_nonneg hh) (Real.rpow_le_one hh.le h1 (by norm_num : (0:ℝ) ≤ 1-39/40))

theorem bounded_input (hq : IsSelfAdjoint Q) (hy : ‖Y‖ ≤ C)
    {u : State} (hu : ‖u‖ = 1) (a t : ℝ) : ‖stage Q a t (Y u)‖ ≤ C := by
  refine ((stage Q a t).le_opNorm (Y u)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (bounded hq a t)).trans
    ((Y.le_opNorm _).trans (by rwa [hu,mul_one]))

namespace Walls
variable (w : Walls X Y Q a τ h C M)

def path (i : ℕ) (t : ℝ) := w.A i t * stage Q a t * Y

theorem derivative (hq : IsSelfAdjoint Q) {i : ℕ} (hi : i < order M) (t : ℝ)
    (u : State) :
    HasDerivAt (energy w.path u (i+1))
      (form (drift (gram (w.A (i+1) t)) (w.B i t) (generator Q a))
        (stage Q a t (Y u))) t :=
  jet_energy (A:=w.A (i+1)) (f:=fun s => stage Q a s (Y u))
    (generator_adjoint hq a) (w.jet i hi t) (trajectory Q a t (Y u))

theorem target (hq : IsSelfAdjoint Q) (hy : ‖Y‖ ≤ C) (hc : 1 ≤ C) (hh : 0 < h) :
    ‖X*stage Q a τ*Y - X*w.path (order M) τ‖ ≤ C^4*h^M := by
  have he : X*stage Q a τ*Y - X*w.path (order M) τ =
      (X-X*w.A (order M) τ)*stage Q a τ*Y := by
    simp only [path,sub_mul,mul_assoc]
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  have ha := (norm_mul_le (X-X*w.A (order M) τ) (stage Q a τ)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (bounded hq a τ)).trans w.inside)
  refine (mul_le_mul ha hy (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_right_comm,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide : 2 ≤ 4)) (by positivity)

theorem start_at (hc : 1 ≤ C) (hh : 0 < h) (h1 : h ≤ 1)
    {i : ℕ} (hi : i < order M) {u : State} (hu : ‖u‖ = 1) :
    energy w.path u (i+1) 0 ≤ C^4 * small h M := by
  rw [energy,path,stage_zero,mul_one]
  have ha := (w.A (i+1) 0 * Y).le_opNorm u
  rw [hu,mul_one] at ha
  refine (pow_le_pow_left₀ (norm_nonneg _) (ha.trans (w.outside i hi)) 2).trans ?_
  have hs := small_nonneg hh M
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ hc (by decide : 2 ≤ 4))
    (by rw [sq]; exact mul_le_of_le_one_right hs (small_le hh h1 M)) (by positivity) (by positivity)

end Walls
#print axioms gap_nonneg
#print axioms small_nonneg
#print axioms small_le
#print axioms bounded_input
#print axioms Walls.derivative
#print axioms Walls.target
#print axioms Walls.start_at
end Helmholtz.P1S4Moving
end

/-! Lemma 4.2, C. Every coefficient in the dynamic tube
estimate follows from the static symbol products. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4TubeOps
open scoped InnerProduct
namespace Helmholtz.P1S4Moving.Walls

variable {X Y Q : Op} {a τ h C M : ℝ}
variable (w : Walls X Y Q a τ h C M)

theorem outer_bound (hq : IsSelfAdjoint Q) (hy : ‖Y‖ ≤ C) (hc : 1 ≤ C)
    {u : State} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    energy w.path u 0 t ≤ C^4 := by
  have hv := bounded_input hq hy hu a t
  have ha := ((w.A 0 t).le_opNorm (stage Q a t (Y u))).trans
    (mul_le_mul (w.outer t ht) hv (norm_nonneg _) (zero_le_one.trans hc))
  exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq (by ring)

theorem propagated (hq : IsSelfAdjoint Q) (hy : ‖Y‖ ≤ C) (hc : 1 ≤ C) (hh : 0 < h)
    {u : State} (hu : ‖u‖ = 1) {i : ℕ} (hi : i < order M) {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    deriv (energy w.path u (i+1)) t ≤ C^4 * gap h * energy w.path u i t + C^4 * small h M := by
  rw [(w.derivative hq hi t u).deriv]
  refine ((w.localize i hi t ht).bound _).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : (4:ℕ) ≠ 0)) (gap_nonneg hh))
      (sq_nonneg _)
  have hv := bounded_input hq hy hu a t
  have hs := small_nonneg hh M
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (mul_nonneg (zero_le_one.trans hc) hs)).trans ?_
  rw [mul_right_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide : 2+1 ≤ 4)) hs

def tube (hq : IsSelfAdjoint Q) (hx : ‖X‖ ≤ C) (hy : ‖Y‖ ≤ C) (hc : 1 ≤ C)
    (hh : 0 < h) (h1 : h ≤ 1) : Tube (X*stage Q a τ*Y) h τ (C^4) M where
  Z := w.path
  R := X
  cutoff := hx.trans (le_self_pow₀ hc (by decide : (4:ℕ) ≠ 0))
  endError := w.target hq hy hc hh
  initial := fun _ hu _ hi => w.start_at hc hh h1 hi hu
  outer := fun _ hu _ ht => w.outer_bound hq hy hc hu ht
  continuous := fun u _ _ hi _ _ => (w.derivative hq hi _ u).continuousAt.continuousWithinAt
  diff := fun u _ _ hi _ _ => (w.derivative hq hi _ u).differentiableAt.differentiableWithinAt
  derivative := fun _ hu _ hi _ ht => w.propagated hq hy hc hh hu hi ht

#print axioms outer_bound
#print axioms propagated
#print axioms tube
end Helmholtz.P1S4Moving.Walls
end
