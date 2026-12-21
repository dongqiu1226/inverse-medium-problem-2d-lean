import CoWKBTransferSteps

/-! Paper 1532–1534. The loss in n differentiations is estimated by
2^n, using the Leibniz rule in the direction Y. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {Y : Velocity} {S : Set Plane} {n : ℕ} {A B : ℝ} {f g : Amplitude}

theorem along_product {x : Plane} (Y : Velocity) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    alongY Y (f*g) x = f x*alongY Y g x + alongY Y f x*g x := by
  unfold alongY
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm,add_comm]

theorem jetBound.times (ho : IsOpen S) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : jetBound Y S n A f) (hg : jetBound Y S n B g) :
    jetBound Y S n (2^n*A*B) (f*g) := by
  induction n generalizing f g with
  | zero =>
    intro x hx
    rw [Pi.mul_apply,norm_mul,pow_zero,one_mul]
    exact mul_le_mul (hf.value x hx) (hg.value x hx) (norm_nonneg _) ha
  | succ n ih =>
    refine ⟨fun x hx ↦ ⟨?_,(hf.1 x hx).2.mul (hg.1 x hx).2⟩,?_⟩
    · rw [Pi.mul_apply,norm_mul]
      refine (mul_le_mul (hf.value x hx) (hg.value x hx) (norm_nonneg _) ha).trans ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg ha hb) (one_le_pow₀ (by norm_num))
    · have he := (ih (hf.restrict (Nat.le_succ n)) hg.2).plus ho
        (ih hf.2 (hg.restrict (Nat.le_succ n)))
      rw [show (2:ℝ)^n.succ*A*B = 2^n*A*B+2^n*A*B by rw [pow_succ]; ring]
      apply he.on_open ho
      intro x hx
      exact (along_product Y ((hf.1 x hx).2.differentiableAt one_ne_zero) ((hg.1 x hx).2.differentiableAt one_ne_zero)).symm

def ibp (Y : Velocity) (r d f : Amplitude) :=
  r * alongY Y f + d * f

def ibpPower (Y : Velocity) (r d : Amplitude) : ℕ → Amplitude → Amplitude
  | 0, f => f
  | n+1, f => ibpPower Y r d n (ibp Y r d f)

def partsCost : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, A => partsCost n A * (2 * 2^n * A)

theorem parts_nonneg (n : ℕ) (ha : 0 ≤ A) : 0 ≤ partsCost n A := by
  induction n with
  | zero => simp [partsCost]
  | succ n ih => rw [partsCost]; positivity

variable {r d : Amplitude}

theorem ibp_one (ho : IsOpen S) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : jetBound Y S n A r) (hd : jetBound Y S n A d)
    (hf : jetBound Y S (n+1) B f) :
    jetBound Y S n (2 * 2^n * A * B) (ibp Y r d f) := by
  rw [show 2 * 2^n * A * B = 2^n*A*B+2^n*A*B by ring]
  exact (hr.times ho ha hb hf.2).plus ho (hd.times ho ha hb (hf.restrict (Nat.le_succ _)))

theorem ibp_bound (ho : IsOpen S) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : jetBound Y S (n-1) A r) (hd : jetBound Y S (n-1) A d)
    (hf : jetBound Y S n B f) :
    ∀ x ∈ S, ‖ibpPower Y r d n f x‖ ≤ partsCost n A*B := by
  induction n generalizing B f with
  | zero => simpa [ibpPower,partsCost] using hf.value
  | succ n ih =>
    have he := ibp_one ho ha hb hr hd hf
    have h := ih (B:=2*2^n*A*B) (by positivity)
      (hr.restrict (by omega)) (hd.restrict (by omega)) he
    simpa only [ibpPower,partsCost,mul_assoc] using h

#print axioms along_product
#print axioms jetBound.times
#print axioms parts_nonneg
#print axioms ibp_one
#print axioms ibp_bound
end Helmholtz.Paper.WKB
end
