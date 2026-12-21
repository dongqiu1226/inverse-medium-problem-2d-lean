import Helmholtz.P1S5Symbol

/-!
Class C. Lemma 5.9, source/main.tex 3072–3104.
Uniform constants are existential and independent of h. Addition,
multiplication and conjugation are closed at every finite order.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

variable {A : Set Plane} {p q : ℝ} {N : ℕ} {f g : ScaledField}

theorem Control.add (hf : Control A p f) (hg : Control A p g) :
    Control A p (fun h z t => f h z t + g h z t) := by
  obtain ⟨hs,C,hC,hb⟩ := hf
  obtain ⟨hs',D,hD,hb'⟩ := hg
  refine ⟨fun h hh z hz => (hs h hh z hz).add (hs' h hh z hz),C+D,by positivity,?_⟩
  intro h hh z ha hz t
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb h hh z ha hz t) (hb' h hh z ha hz t))

theorem Control.mul (hf : Control A p f) (hg : Control A q g) :
    Control A (p+q) (fun h z t => f h z t * g h z t) := by
  obtain ⟨hs,C,hC,hb⟩ := hf
  obtain ⟨hs',D,hD,hb'⟩ := hg
  refine ⟨fun h hh z hz => (hs h hh z hz).mul (hs' h hh z hz),C*D,by positivity,?_⟩
  intro h hh z ha hz t
  have hp := hh.1
  rw [norm_mul,Real.rpow_add hp]
  exact (mul_le_mul (hb h hh z ha hz t) (hb' h hh z ha hz t)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem Control.bar (hf : Control A p f) :
    Control A p (fun h z t => conj (f h z t)) := by
  obtain ⟨hs,C,hC,hb⟩ := hf
  refine ⟨fun h hh z hz => (hs h hh z hz).bar,C,hC,?_⟩
  intro h hh z ha hz t
  rw [Complex.norm_conj]
  exact hb h hh z ha hz t

theorem Symbol.zero (A : Set Plane) (N : ℕ) (p : ℝ) : Symbol A N p (fun _ _ _ => 0) := by
  have he (q : ℝ) : Control A q (fun _ _ _ => 0) :=
    ⟨fun _ _ z _ => Spatial.fixed z _,0,le_rfl,by simp⟩
  induction N generalizing p with
  | zero => exact he p
  | succ N ih =>
    refine ⟨he p,fun i => (ih (p-1)).congr ?_⟩
    intro h hh z hz
    funext t
    simp [part,Dx]

theorem Symbol.fixed (A : Set Plane) (N : ℕ) (c : ℂ) :
    Symbol A N 0 (fun _ _ _ => c) := by
  have he : Control A 0 (fun _ _ _ => c) :=
    ⟨fun _ _ z _ => Spatial.fixed z _,‖c‖,norm_nonneg _,by simp⟩
  cases N with
  | zero => exact he
  | succ N =>
    refine ⟨he,fun i => (Symbol.zero A N _).congr ?_⟩
    intro h hh z hz
    funext t
    simp [part,Dx]

theorem Symbol.add (hf : Symbol A N p f) (hg : Symbol A N p g) :
    Symbol A N p (fun h z t => f h z t + g h z t) := by
  induction N generalizing p f g with
  | zero => exact hf.base.add hg.base
  | succ N ih =>
    refine ⟨hf.base.add hg.base,fun i => (ih (hf.next i) (hg.next i)).congr ?_⟩
    intro h hh z hz
    funext t
    exact (Dx_add (hf.base.1 h hh z hz) (hg.base.1 h hh z hz) (basisVec i) t).symm

theorem Symbol.bar (hf : Symbol A N p f) :
    Symbol A N p (fun h z t => conj (f h z t)) := by
  induction N generalizing p f with
  | zero => exact hf.base.bar
  | succ N ih =>
    refine ⟨hf.base.bar,fun i => (ih (hf.next i)).congr ?_⟩
    intro h hh z hz
    funext t
    change _ = fderiv ℝ (fun y => star (f h y t)) z (basisVec i)
    rw [((hf.base.1 h hh z hz).atPoint t).hasFDerivAt.star.fderiv]
    rfl

theorem Symbol.mul (hf : Symbol A N p f) (hg : Symbol A N q g) :
    Symbol A N (p+q) (fun h z t => f h z t * g h z t) := by
  induction N generalizing p q f g with
  | zero => exact hf.base.mul hg.base
  | succ N ih =>
    refine ⟨hf.base.mul hg.base,?_⟩
    intro i
    have h₁ := ih (hf.next i) hg.weaken
    have h₂ := ih hf.weaken (hg.next i)
    rw [show p-1+q = p+q-1 by ring] at h₁
    rw [show p+(q-1) = p+q-1 by ring] at h₂
    apply (h₁.add h₂).congr
    intro h hh z hz
    funext t
    exact (Dx_mul (hf.base.1 h hh z hz) (hg.base.1 h hh z hz) (basisVec i) t).symm

theorem Symbol.scale (hf : Symbol A N p f) (c : ℂ) :
    Symbol A N p (fun h z t => c*f h z t) := by
  simpa only [zero_add] using (Symbol.fixed A N c).mul hf

theorem Symbol.neg (hf : Symbol A N p f) :
    Symbol A N p (fun h z t => -f h z t) := by
  simpa using hf.scale (-1)

theorem Symbol.sub (hf : Symbol A N p f) (hg : Symbol A N p g) :
    Symbol A N p (fun h z t => f h z t - g h z t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Symbol.sum {ι : Type*} {s : Finset ι} {f : ι → ScaledField}
    (h : ∀ i ∈ s, Symbol A N p (f i)) :
    Symbol A N p (fun u z t => ∑ i ∈ s, f i u z t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Symbol.zero A N p
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

#print axioms Control.add
#print axioms Control.mul
#print axioms Control.bar
#print axioms Symbol.zero
#print axioms Symbol.fixed
#print axioms Symbol.add
#print axioms Symbol.bar
#print axioms Symbol.mul
#print axioms Symbol.scale
#print axioms Symbol.neg
#print axioms Symbol.sub
#print axioms Symbol.sum
end Helmholtz.P1S5Flow
end
