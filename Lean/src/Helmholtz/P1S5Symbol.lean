import Helmholtz.P1S5SpatialFlow

/-!
Class C. Lemma 5.9, source/main.tex 3072–3104.
Uniform spatial symbol classes on any selected subset of the
open unit disk. Derivatives always exist on the entire open disk.
A spatial derivative consumes one power of the scale.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000


abbrev ScaledField := ℝ → Field

def part (i : Fin 2) (f : ScaledField) : ScaledField :=
  fun h z => Dx z (basisVec i) (f h)

def LocalEq (f g : ScaledField) :=
  ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 → f h z = g h z

def Control (A : Set Plane) (p : ℝ) (f : ScaledField) :=
  (∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 → Spatial z (f h)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 1, ∀ z ∈ A, ‖z‖ < 1 → ∀ t, ‖f h z t‖ ≤ C*h^p

def Symbol (A : Set Plane) : ℕ → ℝ → ScaledField → Prop
  | 0, p, f => Control A p f
  | N+1, p, f => Control A p f ∧ ∀ i : Fin 2, Symbol A N (p-1) (part i f)

variable {A : Set Plane} {p q : ℝ} {N : ℕ} {f g : ScaledField}

theorem near_unit {z : Plane} (hz : ‖z‖ < 1) : ∀ᶠ u in 𝓝 z, ‖u‖ < 1 :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds hz)

theorem LocalEq.germ (he : LocalEq f g) {h : ℝ} (hh : h ∈ Ioc 0 1)
    {z : Plane} (hz : ‖z‖ < 1) : f h =ᶠ[𝓝 z] g h :=
  (near_unit hz).mono (fun u hu => he h hh u hu)

theorem LocalEq.part (he : LocalEq f g) (i : Fin 2) :
    LocalEq (P1S5Flow.part i f) (P1S5Flow.part i g) := by
  intro h hh z hz
  funext t
  have ht : (fun y => f h y t) =ᶠ[𝓝 z] fun y => g h y t :=
    (he.germ hh hz).mono (fun y hy => congrFun hy t)
  exact congrArg (fun L : Plane →L[ℝ] ℂ => L (basisVec i)) ht.fderiv_eq

theorem Control.congr (hf : Control A p f) (he : LocalEq f g) :
    Control A p g := by
  obtain ⟨hs,C,hC,hb⟩ := hf
  refine ⟨fun h hh z hz => (hs h hh z hz).congr (he.germ hh hz),C,hC,?_⟩
  intro h hh z ha hz
  rw [← he h hh z hz]
  exact hb h hh z ha hz

theorem Control.relax (hf : Control A p f) (hq : q ≤ p) : Control A q f := by
  obtain ⟨hs,C,hC,hb⟩ := hf
  refine ⟨hs,C,hC,?_⟩
  intro h hh z ha hz t
  exact (hb h hh z ha hz t).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 hq) hC)

theorem Symbol.base (hf : Symbol A N p f) : Control A p f := by
  cases N with
  | zero => exact hf
  | succ N => exact hf.1

theorem Symbol.next (hf : Symbol A (N+1) p f) (i : Fin 2) :
    Symbol A N (p-1) (part i f) := hf.2 i

theorem Symbol.congr (hf : Symbol A N p f) (he : LocalEq f g) :
    Symbol A N p g := by
  induction N generalizing p f g with
  | zero => exact hf.base.congr he
  | succ N ih => exact ⟨hf.base.congr he,fun i => ih (hf.next i) (he.part i)⟩

theorem Symbol.relax (hf : Symbol A N p f) (hq : q ≤ p) : Symbol A N q f := by
  induction N generalizing p q f with
  | zero => exact hf.base.relax hq
  | succ N ih => exact ⟨hf.base.relax hq,fun i => ih (hf.next i) (by linarith)⟩

theorem Symbol.weaken (hf : Symbol A (N+1) p f) : Symbol A N p f := by
  induction N generalizing p f with
  | zero => exact hf.base
  | succ N ih => exact ⟨hf.base,fun i => ih (hf.next i)⟩

#print axioms near_unit
#print axioms LocalEq.germ
#print axioms LocalEq.part
#print axioms Control.congr
#print axioms Control.relax
#print axioms Symbol.base
#print axioms Symbol.next
#print axioms Symbol.congr
#print axioms Symbol.relax
#print axioms Symbol.weaken
end Helmholtz.P1S5Flow
end
