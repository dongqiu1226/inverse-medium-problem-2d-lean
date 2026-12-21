import Helmholtz.P1S5ShiftMode
import Helmholtz.Concentration

/-!
Class C. Lemma 5.9, source/main.tex 3055–3067, 3102–3112.
A strictly positive angular spectrum multiplied by a component of
the initial direction still has no negative frequencies. Reality
then forces the resulting energy to have only its constant mode.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open Helmholtz.Concentration MeasureTheory AddCircle Real
open scoped ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

def Nonnegative (f : ℝ → ℂ) :=
  ∃ u : Wave, (∀ l : ℤ, l < 0 → fourierCoeff u l = 0) ∧ asReal u = f

variable {f g : ℝ → ℂ}

theorem Signed.nonnegative (hf : Signed true f) : Nonnegative f := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨u,fun l hl => hu.vanish (by rw [range_pos];omega),he⟩

theorem Nonnegative.add (hf : Nonnegative f) (hg : Nonnegative g) :
    Nonnegative (fun t => f t + g t) := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  refine ⟨u+v,?_,rfl⟩
  intro l hl
  change extract l (u+v) = 0
  rw [map_add]
  exact (congrArg₂ (·+·) (hu _ hl) (hv _ hl)).trans (add_zero 0)

theorem Nonnegative.scale (hf : Nonnegative f) (c : ℂ) :
    Nonnegative (fun t => c*f t) := by
  obtain ⟨u,hu,rfl⟩ := hf
  refine ⟨c • u,?_,rfl⟩
  intro l hl
  change extract l (c • u) = 0
  rw [map_smul,show extract l u = 0 from hu l hl,smul_zero]

theorem Nonnegative.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Nonnegative (f i)) :
    Nonnegative (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Signed.zero true).nonnegative
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Signed.shift_one (hf : Signed true f) {k : ℤ} (hk : -1 ≤ k) :
    Nonnegative (fun t => asReal (tone k) t * f t) := by
  obtain ⟨u,hu,rfl⟩ := hf
  refine ⟨tone k * u,?_,rfl⟩
  intro l hl
  rw [tone_coefficient]
  exact hu.vanish (by rw [range_pos];omega)

theorem Signed.direction_mul (hf : Signed true f) (i : Fin 2) :
    Nonnegative (fun t => (direction t i:ℂ) * f t) := by
  have hp := hf.shift_one (k:=1) (by norm_num)
  have hn := hf.shift_one (k:=-1) (by norm_num)
  fin_cases i
  · convert (hp.add hn).scale (1/2) using 1
    funext t
    rw [tone_pos,tone_neg]
    change (cos t:ℂ) * f t = _
    ring
  convert (hp.add (hn.scale (-1))).scale (-Complex.I/2) using 1
  funext t
  rw [tone_pos,tone_neg]
  change (sin t:ℂ)*f t = _
  ring_nf
  simp [Complex.I_sq]

theorem real_coeff {u : Wave} (hr : ∀ t, asReal u t = conj (asReal u t)) (l : ℤ) :
    fourierCoeff u l = conj (fourierCoeff u (-l)) := by
  change (∫ x : Angle, fourier (-l) x * u x ∂haarAddCircle) =
    conj (∫ x : Angle, fourier (- -l) x * u x ∂haarAddCircle)
  rw [neg_neg,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [map_mul,← fourier_neg]
  exact congrArg (_ * ·) (hr t)

theorem Nonnegative.constant (hf : Nonnegative f) (hr : ∀ t, f t = conj (f t)) :
    ∀ t, f t = f 0 := by
  obtain ⟨u,hu,rfl⟩ := hf
  have he : u = fourierCoeff u 0 • tone 0 := by
    apply wave_ext
    intro l
    rw [show fourierCoeff (fourierCoeff u 0 • tone 0 : Wave) l =
      fourierCoeff u 0 * fourierCoeff (tone 0) l from map_smul (extract l) _ _,
      tone,fourierCoeff_fourier]
    rcases lt_trichotomy l 0 with h|h|h
    · simp [hu _ h,h.ne]
    · simp [h]
    rw [real_coeff hr l,hu _ (by omega)]
    simp [h.ne']
  intro t
  rw [he]
  simp [asReal,tone]

#print axioms Signed.nonnegative
#print axioms Nonnegative.add
#print axioms Nonnegative.scale
#print axioms Nonnegative.sum
#print axioms Signed.shift_one
#print axioms Signed.direction_mul
#print axioms real_coeff
#print axioms Nonnegative.constant
end Helmholtz.P1S5Angular
end
