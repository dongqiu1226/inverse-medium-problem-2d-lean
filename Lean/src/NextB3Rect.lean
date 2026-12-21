import HourBMeasured

/-! main.tex 1531–1535. Finite-dimensional Cartesian derivative
bounds on an open annulus, with no regularity required at its boundary. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo (basis_expand eval_two inner_basis)
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1600000

variable {K : Type} [NormedField K] [NormedAlgebra ℝ K] {f g : Plane → K}
  {S : Set Plane} {n m : ℕ} {A B C : ℝ} {x : Plane}

def part (i : Fin 2) (f : Plane → K) (x : Plane) := dirOne f x i

def Rect (S : Set Plane) : ℕ → ℝ → (Plane → K) → Prop
  | 0,A,f => ∀ x ∈ S, ‖f x‖ ≤ A
  | n+1,A,f => (∀ x ∈ S, ‖f x‖ ≤ A ∧ ContDiffAt ℝ 1 f x) ∧
      ∀ i : Fin 2, Rect S n A (part i f)

namespace Rect

theorem val (h : Rect S n A f) (hx : x ∈ S) : ‖f x‖ ≤ A := by
  cases n with
  | zero => exact h x hx
  | succ n => exact (h.1 x hx).1

theorem smooth (h : Rect S (n+1) A f) (hx : x ∈ S) : ContDiffAt ℝ 1 f x :=
  (h.1 x hx).2

theorem diff (h : Rect S (n+1) A f) (hx : x ∈ S) : DifferentiableAt ℝ f x :=
  (h.smooth hx).differentiableAt one_ne_zero

theorem next (h : Rect S (n+1) A f) (i : Fin 2) : Rect S n A (part i f) := h.2 i

theorem down (h : Rect S (n+1) A f) : Rect S n A f := by
  induction n generalizing f with
  | zero => exact fun _ hx => h.val hx
  | succ n ih => exact ⟨h.1,fun i => ih (h.next i)⟩

theorem restrict (h : Rect S n A f) (hm : m ≤ n) : Rect S m A f := by
  induction m generalizing f n with
  | zero => exact fun _ hx => h.val hx
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => exact ⟨h.1,fun i => ih (h.next i) (by omega)⟩

theorem enlarge (h : Rect S n A f) (hb : A ≤ B) : Rect S n B f := by
  induction n generalizing f with
  | zero => exact fun _ hx => (h.val hx).trans hb
  | succ n ih => exact ⟨fun x hx => ⟨(h.val hx).trans hb,h.smooth hx⟩,
      fun i => ih (h.next i)⟩

theorem congr (h : Rect S n A f) (ho : IsOpen S) (he : EqOn f g S) :
    Rect S n A g := by
  induction n generalizing f g with
  | zero => exact fun z hz => by rw [← he hz]; exact h.val hz
  | succ n ih =>
    have he' (x : Plane) (hx : x ∈ S) : f =ᶠ[𝓝 x] g :=
      (eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun _ hz => he hz
    refine ⟨fun x hx => ⟨by rw [← he hx]; exact h.val hx,
      (h.smooth hx).congr_of_eventuallyEq (he' x hx).symm⟩,?_⟩
    intro i
    apply ih (h.next i)
    intro x hx
    rw [part,part,dirOne,dirOne,(he' x hx).fderiv_eq]

theorem plus (h : Rect S n A f) (ho : IsOpen S) (h' : Rect S n B g) :
    Rect S n (A+B) (f+g) := by
  induction n generalizing f g with
  | zero => exact fun _ hx => (norm_add_le _ _).trans (add_le_add (h.val hx) (h'.val hx))
  | succ n ih =>
    refine ⟨fun _ hx => ⟨(norm_add_le _ _).trans (add_le_add (h.val hx) (h'.val hx)),
      (h.smooth hx).add (h'.smooth hx)⟩,?_⟩
    intro i
    apply (ih (h.next i) (h'.next i)).congr ho
    intro z hz
    unfold part dirOne
    rw [fderiv_add (h.diff hz) (h'.diff hz)]
    rfl

theorem neg (h : Rect S n A f) (ho : IsOpen S) : Rect S n A (-f) := by
  induction n generalizing f with
  | zero => exact fun z hz => by rw [Pi.neg_apply,norm_neg]; exact h.val hz
  | succ n ih =>
    refine ⟨fun z hz => ⟨by rw [Pi.neg_apply,norm_neg]; exact h.val hz,(h.smooth hz).neg⟩,?_⟩
    intro i
    apply (ih (h.next i)).congr ho
    intro z hz
    change -part i f z = fderiv ℝ (-f) z _
    rw [((h.diff hz).hasFDerivAt.neg).fderiv]
    rfl

theorem product_rule (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    part i (f*g) x = f x * part i g x + part i f x * g x := by
  unfold part dirOne
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm,add_comm]

theorem times (h : Rect S n A f) (ho : IsOpen S) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h' : Rect S n B g) : Rect S n (2^n*A*B) (f*g) := by
  induction n generalizing f g with
  | zero =>
    intro x hx
    rw [Pi.mul_apply,norm_mul,pow_zero,one_mul]
    exact mul_le_mul (h.val hx) (h'.val hx) (norm_nonneg _) ha
  | succ n ih =>
    refine ⟨fun x hx => ⟨?_,(h.smooth hx).mul (h'.smooth hx)⟩,?_⟩
    · rw [Pi.mul_apply,norm_mul]
      refine (mul_le_mul (h.val hx) (h'.val hx) (norm_nonneg _) ha).trans ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg ha hb) (one_le_pow₀ (by norm_num))
    intro i
    have hh := (ih h.down (h'.next i)).plus ho (ih (h.next i) h'.down)
    rw [show (2:ℝ)^(n+1)*A*B=2^n*A*B+2^n*A*B by rw [pow_succ]; ring]
    exact hh.congr ho fun x hx => (product_rule (h.diff hx) (h'.diff hx) i).symm

theorem constant (S : Set Plane) (n : ℕ) (c : K) (hc : ‖c‖ ≤ A) :
    Rect S n A (fun _ => c) := by
  induction n generalizing c with
  | zero => exact fun _ _ => hc
  | succ n ih =>
    refine ⟨fun _ _ => ⟨hc,contDiffAt_const⟩,?_⟩
    intro i
    have he : part i (fun _ => c) = fun _ => 0 := by
      funext x
      simp [part,dirOne]
    rw [he]
    exact ih _ (by rw [norm_zero]; exact (norm_nonneg _).trans hc)

theorem complex {a : ScalarField} (h : Rect S n A a) (ho : IsOpen S) :
    Rect S n A (asComplex a) := by
  induction n generalizing a with
  | zero => exact fun x hx => by simpa [asComplex] using h.val hx
  | succ n ih =>
    refine ⟨fun x hx => ⟨by simpa [asComplex] using h.val hx,
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (h.smooth hx)⟩,?_⟩
    intro i
    apply (ih (h.next i)).congr ho
    intro x hx
    exact (complex_along a (fun _ => basisVec i) x (h.diff hx)).symm
end Rect

#print axioms Rect.times
#print axioms Rect.complex
end Helmholtz.Simple.Upper.Defect.Shell
end
