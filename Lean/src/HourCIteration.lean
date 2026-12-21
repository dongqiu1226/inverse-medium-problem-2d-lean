import HourCDivision

/-!
A finite solver on real windows. The residual identity is pointwise
on separated frequencies. Its estimate uses only the two bounded
symbol operations and the exact affine product rule for the chart.
-/
noncomputable section
namespace Helmholtz.Instability.RealWindow
open OffAxis

variable {J : ℕ} {Y : Type}
variable {S I : Type*} [AddCommGroup S] [Module ℝ S] {p : Jets S I}
variable {c R : ℝ} {a : ℤ} {l s : ℕ}
variable (hp : Chart p c R) (hc : 0 < c) (B : Step J Y S)

def update (a : ℤ) (w : Point J Y) (u : S) := -B w (divide hp hc a w u)

def packet (a : ℤ) (w : Point J Y) (u : S) : ℕ → S
  | 0 => 0
  | n+1 => divide hp hc a w u + packet a w (update hp hc B a w u) n

theorem packet_zero (a : ℤ) (w : Point J Y) (n : ℕ) :
    packet hp hc B a w 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packet,update,divide_zero,map_zero,neg_zero,ih,add_zero]

theorem equation {w : Point J Y} (hs : Separated c a w) (n : ℕ) (u : S) :
    u - (leading hp a w + B w) (packet hp hc B a w u n) =
    (update hp hc B a w)^[n] u := by
  induction n generalizing u with
  | zero => simp [packet]
  | succ n ih =>
    rw [packet,map_add,← sub_sub,AddMonoidHom.add_apply,divides hp hc hs]
    rw [show u - (u + B w (divide hp hc a w u)) = update hp hc B a w u by
      unfold update; abel]
    rw [ih,Function.iterate_succ_apply]

variable {B} {f : Point J Y → S}

theorem update_gain (hB : FirstOrder p B) (ha : a ≠ 0) (hf : Size p l s f) :
    Size p l (s+1) (fun w => update hp hc B a w (f w)) :=
  (hB l s _ (hf.divide hp hc ha)).neg

theorem iterated_gain (hB : FirstOrder p B) (ha : a ≠ 0) (hf : Size p l 0 f) (n : ℕ) :
    Size p l n (fun w => (update hp hc B a w)^[n] (f w)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact update_gain hp hc hB ha ih

theorem packet_size (hB : FirstOrder p B) (ha : a ≠ 0) (hf : Size p l s f) (n : ℕ) :
    Size p l s (fun w => packet hp hc B a w (f w) n) := by
  induction n generalizing f s with
  | zero => exact size_zero _ _ _
  | succ n ih =>
    simp only [packet]
    exact (hf.divide hp hc ha).add
      ((ih (update_gain hp hc hB ha hf)).weaken le_rfl (Nat.le_succ _))

theorem Size.congr {g : Point J Y → S} (hf : Size p l s f) (he : Large (fun w => f w = g w)) :
    Size p l s g := by
  intro t
  obtain ⟨C,hC,h⟩ := hf t
  refine ⟨C,hC,(h.and he).mono ?_⟩
  intro w hw
  rw [← hw.2]
  exact hw.1

theorem parametrix (hB : FirstOrder p B) (ha : a ≠ 0) (hf : Size p l 0 f) (n : ℕ) :
    let u := fun w => packet hp hc B a w (f w) n
    Size p l 0 u ∧ Size p (l+J) 0 (fun w => w.μ⁻¹ • u w) ∧
    Size p l n (fun w => f w - (leading hp a w + B w) (u w)) := by
  intro u
  have h := packet_size hp hc hB ha hf n
  exact ⟨h,h.restore,(iterated_gain hp hc hB ha hf n).congr
    ((separated hc ha).mono (fun w hw => (equation hp hc B hw n (f w)).symm))⟩

def Estimate {X : Type*} [NormedAddCommGroup X] (l s : ℕ) (v : Point J Y → X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ Large fun w => ‖v w‖ ≤ C * weight l s w

def Rapid {X : Type*} [NormedAddCommGroup X] (v : Point J Y → X) : Prop :=
  ∀ s : ℕ, Estimate 0 s v

variable {X : Type*} [NormedAddCommGroup X] {u v : Point J Y → X}

theorem Estimate.add (hu : Estimate l s u) (hv : Estimate l s v) :
    Estimate l s (fun w => u w + v w) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,k⟩ := hv
  refine ⟨C+D,add_nonneg hC hD,(h.and k).mono ?_⟩
  intro w hw
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hw.1 hw.2)

theorem Estimate.neg (hu : Estimate l s u) : Estimate l s (fun w => -u w) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw
  rw [norm_neg]
  exact hw

theorem Estimate.congr (hu : Estimate l s u) (he : Large (fun w => u w = v w)) :
    Estimate l s v := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,(h.and he).mono ?_⟩
  intro w hw
  rw [← hw.2]
  exact hw.1

theorem Estimate.weaken (hu : Estimate l s u) {b : ℕ} (hb : l ≤ b) : Estimate b s u := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw
  have := w.pos
  exact hw.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ w.large hb) (by positivity : 0 ≤ w.N^s)) hC)

theorem Estimate.absorb (hu : Estimate l s u) {b : ℝ} (hs : b + l + 1 ≤ (s:ℝ)) :
    Large fun w => ‖u w‖ ≤ w.N^(-b) := by
  obtain ⟨C,hC,T,hT⟩ := hu
  refine ⟨max T C,?_⟩
  intro w hw
  obtain ⟨ht,hc⟩ := max_le_iff.mp hw
  refine (hT w ht).trans ((mul_le_mul_of_nonneg_right hc (weight_pos l s w).le).trans ?_)
  have hn := w.pos
  unfold weight
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < w.N^s),
    ← Real.rpow_natCast w.N l,← Real.rpow_natCast w.N s,
    ← Real.rpow_add hn]
  calc
    _ = w.N^(1+(l:ℝ)) := by rw [Real.rpow_add hn,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le w.large (by linarith)

#print axioms equation
#print axioms parametrix
#print axioms Estimate.absorb
end Helmholtz.Instability.RealWindow
end
