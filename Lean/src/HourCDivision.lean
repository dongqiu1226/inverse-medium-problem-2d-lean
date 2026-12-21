import HourCRealWindow

/-!
Real N version of the finite nonzero-mode parametrix. The inverse is
constructed with the actual shifted divisor, before iteration. The proof
uses triangular jet estimates and keeps one common polynomial order.
-/
noncomputable section
open scoped ContDiff Classical
namespace Helmholtz.Instability.RealWindow
open OffAxis

variable {J : ℕ} {Y : Type}
variable {S I : Type*} [AddCommGroup S] [Module ℝ S] {p : Jets S I}
variable {c R : ℝ} {a : ℤ} {l s : ℕ}

def etaOp (hp : Chart p c R) : S →+ S where
  toFun := scalarAction hp id contDiffOn_id
  map_zero' := by
    refine hp.ext _ _ ?_
    intro i hi
    rw [action_matches hp _ contDiffOn_id _ i hi]
    simp
  map_add' := scalar_add hp _ contDiffOn_id

def leading (hp : Chart p c R) (a : ℤ) (w : Point J Y) : S →+ S where
  toFun u := (2*(a:ℝ)) • etaOp hp u + ((a:ℝ)^2 * w.μ) • u
  map_zero' := by simp
  map_add' := by
    intro u v
    simp only [map_add,smul_add]
    abel

theorem leading_jet (hp : Chart p c R) (a : ℤ) (w : Point J Y) (u : S) (i : I) (j : ℕ) :
    p.value i j (leading hp a w u) =
    (divisorAt a w (p.eta i) : ℂ) * p.value i j u +
      ((2*(a:ℝ)*j:ℝ) : ℂ) * p.value i (j-1) u := by
  refine hp.affine (2*(a:ℝ)) ((a:ℝ)^2*w.μ) u _ ?_ i j
  intro i hi
  have he : p.value i 0 (etaOp hp u) = (p.eta i:ℂ)*p.value i 0 u :=
    action_matches hp _ contDiffOn_id u i hi
  change p.value i 0 ((2*(a:ℝ)) • etaOp hp u + ((a:ℝ)^2 * w.μ) • u) = _
  rw [map_add,map_smul,map_smul,he]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem reciprocal_smooth {w : Point J Y} (hc : 0 < c) (hs : Separated c a w) :
    ContDiffOn ℝ ∞ (fun η => (divisorAt a w η)⁻¹) (cutRegion c) := by
  have h : ContDiffOn ℝ ∞ (divisorAt a w) (cutRegion c) := by
    unfold divisorAt
    fun_prop
  exact h.inv (fun η hη => abs_pos.mp ((half_pos hc).trans_le (hs η hη)))

def divide (hp : Chart p c R) (hc : 0 < c) (a : ℤ) (w : Point J Y) (u : S) : S :=
  if hs : Separated c a w then scalarAction hp _ (reciprocal_smooth hc hs) u else 0

theorem divide_zero (hp : Chart p c R) (hc : 0 < c) (a : ℤ) (w : Point J Y) :
    divide hp hc a w 0 = 0 := by
  unfold divide
  split
  · refine hp.ext _ _ ?_
    intro i hi
    rw [action_matches hp _ _ _ i hi]
    simp
  rfl

theorem divides (hp : Chart p c R) (hc : 0 < c) {w : Point J Y} (hs : Separated c a w)
    (u : S) : leading hp a w (divide hp hc a w u) = u := by
  refine hp.ext _ _ ?_
  intro i hi
  have hn : divisorAt a w (p.eta i) ≠ 0 :=
    abs_pos.mp ((half_pos hc).trans_le (hs _ (hp.lower i)))
  rw [leading_jet,divide,dif_pos hs,action_matches hp _ _ _ i hi]
  simp only [Nat.cast_zero,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,
    Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn),one_mul]

variable {f : Point J Y → S}

theorem Size.divide (hf : Size p l s f) (hp : Chart p c R) (hc : 0 < c) (ha : a ≠ 0) :
    Size p l s (fun w => RealWindow.divide hp hc a w (f w)) := by
  intro t
  obtain ⟨C,hC,h⟩ := hf t
  let v := fun w => RealWindow.divide hp hc a w (f w)
  obtain ⟨T,hT⟩ := h.and (separated hc ha)
  have step (w : Point J Y) (hw : T ≤ w.N) (i : I) (hi : p.tier i ≤ t)
      (j : ℕ) (hj : j ≤ t) :
      c/2 ≤ ‖(divisorAt a w (p.eta i):ℂ)‖ ∧
      ‖(divisorAt a w (p.eta i):ℂ)*p.value i j (v w) +
        ((2*(a:ℝ)*j:ℝ):ℂ)*p.value i (j-1) (v w)‖ ≤ C*weight l s w := by
    obtain ⟨h₀,h₁⟩ := hT w hw
    constructor
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact h₁ _ (hp.lower i)
    rw [← leading_jet hp a w (v w) i j,show leading hp a w (v w) = f w from divides hp hc h₁ _]
    exact h₀ i hi j hj
  have bounded (n : ℕ) (hn : n ≤ t) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ w : Point J Y, T ≤ w.N → ∀ i, p.tier i ≤ t →
        ∀ j ≤ n, ‖p.value i j (v w)‖ ≤ D*weight l s w := by
    induction n with
    | zero =>
      refine ⟨C/(c/2),by positivity,?_⟩
      intro w hw i hi j hj
      obtain rfl : j = 0 := by omega
      obtain ⟨hA,he⟩ := step w hw i hi 0 hn
      simp only [Nat.cast_zero,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,norm_mul] at he
      rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hc),mul_comm]
      exact (mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans he
    | succ n ih =>
      obtain ⟨D,hD,hd⟩ := ih (by omega)
      have hh : 0 ≤ OffAxis.slope a t := by unfold OffAxis.slope; positivity
      refine ⟨(C+OffAxis.slope a t*D)/(c/2),by positivity,?_⟩
      intro w hw i hi j hj
      obtain ⟨hA,he⟩ := step w hw i hi j (hj.trans hn)
      exact affine_estimate hc hA (slope_bound a (hj.trans hn))
        (hd w hw i hi (j-1) (by omega)) he
  obtain ⟨D,hD,hd⟩ := bounded t le_rfl
  exact ⟨D,hD,T,hd⟩

abbrev Step (J : ℕ) (Y : Type) (S : Type*) [AddCommGroup S] :=
  Point J Y → S →+ S

def StableStep (p : Jets S I) (U : Step J Y S) : Prop :=
  ∀ l s : ℕ, ∀ f, Size p l s f → Size p l s (fun w => U w (f w))

def FirstOrder (p : Jets S I) (B : Step J Y S) : Prop :=
  ∀ l s : ℕ, ∀ f, Size p l s f → Size p l (s+1) (fun w => B w (f w))

def remainder (a : ℤ) (T U : Step J Y S) : Step J Y S :=
  fun w => {
    toFun := fun u => w.k⁻¹ • ((2*(a:ℝ)) • T w u) + (w.k⁻¹ / w.μ) • U w u
    map_zero' := by simp
    map_add' := by
      intro u v
      simp only [map_add,smul_add]
      abel }

theorem Size.constant (hf : Size p l s f) (b : ℝ) :
    Size p l s (fun w => b • f w) := by
  intro t
  obtain ⟨C,hC,h⟩ := hf t
  refine ⟨|b| * C,by positivity,h.mono ?_⟩
  intro w hw i hi j hj
  rw [map_smul,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw i hi j hj) (abs_nonneg _)

theorem first_order {T U : Step J Y S} (hT : StableStep p T) (hU : StableStep p U)
    (a : ℤ) : FirstOrder p (remainder a T U) := by
  intro l s f hf
  change Size p l (s+1) (fun w => w.k⁻¹ • ((2*(a:ℝ)) • T w (f w)) +
    (w.k⁻¹ / w.μ) • U w (f w))
  apply Size.add
  · refine ((hT _ _ _ hf).constant (2*(a:ℝ))).gain (fun w => w.k⁻¹) ?_
    intro w
    rw [abs_of_pos (inv_pos.mpr w.kpos)]
    simpa only [one_div] using one_div_le_one_div_of_le w.pos w.mid
  · refine (hU _ _ _ hf).gain (fun w => w.k⁻¹ / w.μ) ?_
    intro w
    rw [w.shift.2.2.2,abs_of_pos (inv_pos.mpr w.pos)]

#print axioms divides
#print axioms Size.divide
#print axioms first_order
end Helmholtz.Instability.RealWindow
end
