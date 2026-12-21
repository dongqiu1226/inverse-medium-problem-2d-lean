import Helmholtz.P1S6Energy

/-! Section 6. The spectral gap on the orthogonal complement of a finite
family of guided modes. The induction uses the explicit inverse on the
line and avoids a spectral completeness assumption. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def Complement (q : ℝ) (m : ℕ) (f : ℝ → ℝ) :=
  ∀ j : ℕ, j < m → pair f (mode q j) = 0

variable {q : ℝ} {m : ℕ} {f g : ℝ → ℝ}

theorem Complement.step (hq : (m:ℝ)+1 ≤ q) (hf : Regular f)
    (ho : Complement q (m+1) f) :
    ∃ g, Regular g ∧ raise q g = f ∧ Complement (q-1) m g := by
  have hp : 0 < q := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h0 : pair (ground q) f = 0 := by
    rw [pair_symm]
    simpa [mode,ladder] using ho 0 (Nat.zero_lt_succ _)
  have hr := back_regular hp hf.toDecays h0
  have he := raise_back hp hf.toDecays
  refine ⟨back q f,hr,he,fun j hj => ?_⟩
  have hlt : (j:ℝ) < m := by exact_mod_cast hj
  have ht : ((j+1:ℕ):ℝ) < q := by rw [Nat.cast_succ]; linarith
  have hs := ho (j+1) (Nat.succ_lt_succ hj)
  rw [← he, ← pair_lower q hr (mode_regular _ ht),mode_lower_step,pair_scale] at hs
  have hc : 0 < q^2 - (q-1-j)^2 := by
    rw [sq_sub_sq]
    exact mul_pos (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  exact (mul_eq_zero.mp hs).resolve_left hc.ne'

theorem Complement.lower_bound (hq : (m:ℝ) ≤ q) (hf : Regular f)
    (ho : Complement q m f) :
    (q^2-(q-m)^2) * pair f f ≤ pair (lower q f) (lower q f) := by
  induction m generalizing q f with
  | zero => simpa using (pair_nonneg (lower q f))
  | succ m ih =>
    rw [Nat.cast_succ] at hq ⊢
    obtain ⟨g,hg,he,ho'⟩ := ho.step hq hf
    let c := q^2-(q-((m:ℝ)+1))^2
    have hc : 0 ≤ c := by
      unfold c
      rw [sq_sub_sq]
      exact mul_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m])
        (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    have hb : c*pair g g ≤ pair f f := by
      rw [pair_factor hf hg he]
      unfold c
      linear_combination ih (by linarith : (m:ℝ) ≤ q-1) hg ho'
    have hs := pair_nonneg (fun y => lower q f y - c*g y)
    rw [pair_square (hf.lower_decay q) hg.toDecays, pair_lower q hg hf,he] at hs
    change c * pair f f ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hb hc]

theorem pair_transverse (q : ℝ) (hf : Regular f) (hg : Regular g)
    (ht : Decays (transverse q f)) :
    pair (transverse q f) g =
      pair (lower q f) (lower q g) - q^2*pair f g := by
  have hr : Regular (lower q f) := by
    apply Regular.of_raise (q:=q) (hf.lower_decay q)
    rw [funext (factor_left q hf.smooth)]
    exact ht.add (hf.toDecays.scale _)
  rw [pair_lower q hr hg,funext (factor_left q hf.smooth),pair_symm (fun y => transverse q f y + q^2 * f y) g,
    pair_add hg.toDecays ht (hf.toDecays.scale _),pair_scale,
    pair_symm g f,pair_symm g (transverse q f),add_sub_cancel_right]

theorem Complement.form (hq : (m:ℝ) ≤ q) (hf : Regular f)
    (ht : Decays (transverse q f)) (ho : Complement q m f) :
    -(q-m)^2 * pair f f ≤ pair (transverse q f) f := by
  rw [pair_transverse q hf hf ht]
  linear_combination ho.lower_bound hq hf

def shifted (q ξ : ℝ) (f : ℝ → ℝ) (y : ℝ) := transverse q f y + ξ^2 * f y

theorem Complement.coercivity {ξ : ℝ} (hq : (m:ℝ) ≤ q) (hξ : q-m ≤ |ξ|)
    (hf : Regular f) (ht : Decays (transverse q f)) (ho : Complement q m f) :
    (ξ^2-(q-m)^2)^2 * pair f f ≤ pair (shifted q ξ f) (shifted q ξ f) := by
  let c := ξ^2-(q-m)^2
  have hc : 0 ≤ c := sub_nonneg.mpr (sq_le_sq.mpr (by rwa [abs_of_nonneg (sub_nonneg.mpr hq)]))
  have hb : c * pair f f ≤ pair f (shifted q ξ f) := by
    unfold shifted
    rw [pair_add hf.toDecays ht (hf.toDecays.scale _),pair_scale,
      pair_symm f (transverse q f)]
    unfold c
    linear_combination ho.form hq hf ht
  have hs := pair_nonneg (fun y => shifted q ξ f y - c * f y)
  have hd : Decays (shifted q ξ f) := ht.add (hf.toDecays.scale _)
  rw [pair_square hd hf.toDecays] at hs
  change c^2 * pair f f ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hb hc]

#print axioms Complement.step
#print axioms Complement.lower_bound
#print axioms pair_transverse
#print axioms Complement.form
#print axioms Complement.coercivity
end Helmholtz.Instability.P1Strip
