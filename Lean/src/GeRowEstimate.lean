import GeCap

/-!
Appendix B.2, lines 2991–2998. Classification C.
Bounding the derivative of a mixed row uses one factor h^{-1} per
spatial differentiation and one position variation. Only positive
orders of the position have to carry the compensating factor h.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def MovingAt (N : ℕ) (A s B h : ℝ) (y : ℝ → Plane) : Prop :=
  NearC N y s ∧ 0 ≤ B ∧ ∀ l : Fin 2, ∀ j : ℕ, 0 < j → j ≤ N →
    |rc (fun u ↦ y u l) s j| ≤ h*B * weight N A j

def chainCost (N : ℕ) (B C : ℝ) :=
  C + ((N:ℝ)+1)*C*(((N:ℝ)+1)*B) + ((N:ℝ)+1)*C*(((N:ℝ)+1)*B)

variable {N k : ℕ} {A s B C h : ℝ} {y : ℝ → Plane} {f : ℝ → ℝ}

theorem NearC.deriv_at (hf : NearC (k+1) f s) : NearC k (deriv f) s := by
  apply (hf.axis_at 1 le_rfl).congr
  filter_upwards [hf.around] with u hu
  exact (line_derivative straight_id (hu.diff (by omega))).deriv

theorem MovingAt.shift_smooth (hy : MovingAt N A s B h y)
    (hk : k+1 ≤ N) (l : Fin 2) : NearC k (shift y h l) s := by
  have hd := ((hy.1.column l).mono hk).deriv_at
  filter_upwards [hd] with u hu
  unfold shift
  simp only [div_eq_mul_inv]
  exact hu.mul contDiffAt_const

theorem MovingAt.shift_bound (hy : MovingAt N A s B h y)
    (hh : 0 < h) (ha : 1 ≤ A) (hk : k+1 ≤ N) (l : Fin 2) :
    |rc (shift y h l) s k| ≤ ((N:ℝ)+1)*B * weight N A (k+1) := by
  have hd := ((hy.1.column l).mono hk).deriv_at
  have he : shift y h l = (fun u ↦ h⁻¹ * deriv (fun r ↦ y r l) u) := by
    funext u
    simp [shift,div_eq_mul_inv,mul_comm]
  have h₁ : ((k+1:ℕ):ℝ) ≤ (N:ℝ)+1 := by
    have h₂ : ((k+1:ℕ):ℝ) ≤ N := by exact_mod_cast hk
    linarith
  have h₂ := hy.2.2 l _ (Nat.succ_pos k) hk
  rw [he,hd.rc_scale le_rfl,rc_shift,abs_mul,abs_mul,
    abs_of_pos (inv_pos.mpr hh),abs_of_nonneg (by positivity : 0 ≤ ((k+1:ℕ):ℝ))]
  calc
    _ ≤ h⁻¹ * (((N:ℝ)+1) * (h*B * weight N A (k+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
        (inv_pos.mpr hh).le
    _ = _ := by field_simp

theorem MovingAt.product (hy : MovingAt N A s B h y) (hh : 0 < h)
    (ha : 1 ≤ A) (hk : k+1 ≤ N) (hf : Cap N A s k C f) (l : Fin 2) :
    |rc (fun u ↦ f u * shift y h l u) s k| ≤
      ((N:ℝ)+1)*C*(((N:ℝ)+1)*B) * weight N A (k+1) :=
  rc_product_bound ha (by omega) hk hf.1 (hy.shift_smooth hk l) le_rfl hf.2.1
    (mul_nonneg (by positivity) hy.2.1) hf.2.2
    (fun _ hi ↦ hy.shift_bound hh ha (by omega) l)

theorem chainCost_scale (N : ℕ) (B C h : ℝ) :
    chainCost N B (C*h) = chainCost N B C * h := by unfold chainCost; ring

theorem chainCost_lower (N : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    C ≤ chainCost N B C := by
  unfold chainCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem rate_bound {M : MetricFamily} {i : ℕ} {w : Indices}
    (hy : MovingAt N A s B h y) (hh : 0 < h) (ha : 1 ≤ A) (hk : k+1 ≤ N)
    (h₀ : Cap N A s k C (clocked M h y (i+1) w))
    (h₁ : Cap N A s k C (clocked M h y i (0::w)))
    (h₂ : Cap N A s k C (clocked M h y i (1::w))) :
    |rc (rowRate M h y i w) s k| ≤ chainCost N B C * weight N A (k+1) := by
  have hmul (l : Fin 2) {f : ℝ → ℝ} (hf : Cap N A s k C f) :
      NearC k (fun u ↦ f u * shift y h l u) s := by
    filter_upwards [hf.1,hy.shift_smooth hk l] with u hu hv
    exact hu.mul hv
  have hsum : NearC k (fun u ↦
      clocked M h y (i+1) w u + clocked M h y i (0::w) u * shift y h 0 u) s := by
    filter_upwards [h₀.1,hmul 0 h₁] with u hu hv
    exact hu.add hv
  unfold rowRate chainCost
  rw [hsum.rc_add (hmul 1 h₂) le_rfl,h₀.1.rc_add (hmul 0 h₁) le_rfl,add_mul,add_mul]
  have h₃ := (h₀.2.2 _ le_rfl).trans
    (mul_le_mul_of_nonneg_left (weight_mono ha (Nat.le_succ k) N) h₀.2.1)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₃ (hy.product hh ha hk h₁ 0)))
    (hy.product hh ha hk h₂ 1))

#print axioms NearC.deriv_at
#print axioms MovingAt.shift_smooth
#print axioms MovingAt.shift_bound
#print axioms MovingAt.product
#print axioms chainCost_scale
#print axioms chainCost_lower
#print axioms rate_bound
end Helmholtz.Concentration.BTwo.Ge
end
