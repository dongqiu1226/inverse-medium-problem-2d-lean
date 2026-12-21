import Mathlib

/-!
# Rotation of the two full volume equations

Class C, Lemma 5.8. The index N is the *integer angular frequency*
of the coefficient. The observation frequency k is real. A rotation
through π/N exchanges the two media. Only the volume equation at this
fixed k and its uniqueness are needed for the parity identity. No
linearization, Born series, or decay estimate for the far field is used.
-/

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
namespace Helmholtz.Optimality.AngularParity

def rootPhase (N : ℕ) (j : ℤ) : ℂ :=
  Complex.exp ((j:ℂ) * ((Real.pi:ℂ)*Complex.I) / (N:ℂ))

theorem phase_unit (N : ℕ) (j : ℤ) : ‖rootPhase N j‖ = 1 := by
  have he : (j:ℂ)*((Real.pi:ℂ)*Complex.I)/(N:ℂ) =
      (((j:ℝ)*Real.pi / (N:ℝ) : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [rootPhase,he]
  simp [Complex.norm_exp,Complex.mul_re]

theorem phase_cancel (N : ℕ) (j : ℤ) :
    rootPhase N j * conj (rootPhase N j) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_unit]
  norm_num

theorem phase_power (N : ℕ) (j : ℤ) :
    (rootPhase N 1)^j = rootPhase N j := by
  unfold rootPhase
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem opposite_odd {N : ℕ} (hN : 0 < N) {i j : ℤ}
    (h : rootPhase N i = -rootPhase N j) :
    ∃ r : ℤ, i-j = (2*r+1)*(N:ℤ) := by
  let B := (Real.pi:ℂ)*Complex.I
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hB : B ≠ 0 := mul_ne_zero hπ Complex.I_ne_zero
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnonzero : rootPhase N j ≠ 0 := Complex.exp_ne_zero _
  have he : Complex.exp ((i:ℂ)*B/N-(j:ℂ)*B/N-B) = 1 := by
    rw [Complex.exp_sub,Complex.exp_sub]
    change (rootPhase N i / rootPhase N j) / Complex.exp ((Real.pi:ℂ)*Complex.I) = _
    rw [h,Complex.exp_pi_mul_I,neg_div,div_self hnonzero]
    norm_num
  obtain ⟨r,hr⟩ := Complex.exp_eq_one_iff.mp he
  have haux := congrArg (fun z : ℂ => z*(N:ℂ)) hr
  simp only [sub_mul,div_mul_cancel₀ _ hn] at haux
  have heq : (i:ℂ)-(j:ℂ) = (2*(r:ℂ)+1)*N := by
    apply mul_right_cancel₀ hB
    unfold B at *
    linear_combination haux
  exact ⟨r,by exact_mod_cast heq⟩

theorem high_index {N : ℕ} (hN : 0 < N) {i j : ℤ}
    (h : rootPhase N i = -rootPhase N j) :
    N ≤ 2*i.natAbs ∨ N ≤ 2*j.natAbs := by
  obtain ⟨r,hr⟩ := opposite_odd hN h
  have hn : (0:ℤ) ≤ N := by omega
  by_cases hs : 0 ≤ r
  · have hv : (N:ℤ) ≤ i-j := by rw [hr]; nlinarith
    omega
  · have hv : i-j ≤ -(N:ℤ) := by
      have hr' : r ≤ -1 := by omega
      rw [hr]
      nlinarith
    omega

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev Operator (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :=
  V →L[ℂ] V

/-- Read out the complete field using the same fixed density on the
support disk. The factor λ includes the physical normalization of the
angular basis, the Green function and the powers of k. -/
def entry (lam : ℂ) (f : ℤ → V) (M : Bool → Operator V)
    (u : Bool → ℤ → V) (s : Bool) (i j : ℤ) : ℂ :=
  lam * inner ℂ (f i) (M s (u s j))

def difference (lam : ℂ) (f : ℤ → V) (M : Bool → Operator V)
    (u : Bool → ℤ → V) (i j : ℤ) : ℂ :=
  entry lam f M u false i j - entry lam f M u true i j

/-- The represented fields are actual solutions of the full equation.
Here G includes the factor k². The scattering matrix is not an input. -/
def Equation (G : Operator V) (f : ℤ → V) (M : Bool → Operator V)
    (u : Bool → ℤ → V) : Prop :=
  ∀ s j, u s j = f j + G (M s (u s j))

def Unique (G : Operator V) (M : Bool → Operator V) : Prop :=
  ∀ s x, x = G (M s x) → x = 0

variable {G U : Operator V} {f : ℤ → V} {M : Bool → Operator V}
    {u : Bool → ℤ → V} {N : ℕ}

theorem rotate_field (heq : Equation G f M u) (huniq : Unique G M)
    (hG : ∀ x, U (G x) = G (U x))
    (hM : ∀ s x, U (M s x) = M (!s) (U x))
    (hf : ∀ j, U (f j) = rootPhase N j • f j)
    (s : Bool) (j : ℤ) :
    U (u s j) = rootPhase N j • u (!s) j := by
  have h₁ := congrArg U (heq s j)
  rw [map_add,hf,hG,hM] at h₁
  have h₂ := congrArg (fun v : V => rootPhase N j • v) (heq (!s) j)
  simp only [smul_add] at h₂
  apply sub_eq_zero.mp
  apply huniq (!s)
  rw [map_sub,map_sub,map_smul,map_smul]
  exact (congrArg₂ (fun a b : V => a-b) h₁ h₂).trans (by abel)

theorem entry_exchange (heq : Equation G f M u) (huniq : Unique G M)
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (hG : ∀ x, U (G x) = G (U x))
    (hM : ∀ s x, U (M s x) = M (!s) (U x))
    (hf : ∀ j, U (f j) = rootPhase N j • f j)
    (lam : ℂ) (s : Bool) (i j : ℤ) :
    rootPhase N i * entry lam f M u s i j =
      rootPhase N j * entry lam f M u (!s) i j := by
  have he := hU (f i) (M s (u s j))
  rw [hf,hM,rotate_field heq huniq hG hM hf,map_smul,inner_smul_left,inner_smul_right] at he
  unfold entry
  rw [← he]
  calc
    _ = (rootPhase N i * conj (rootPhase N i)) *
        (rootPhase N j * (lam * inner ℂ (f i) (M (!s) (u (!s) j)))) := by ring
    _ = _ := by rw [phase_cancel,one_mul]

theorem selection (heq : Equation G f M u) (huniq : Unique G M)
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (hG : ∀ x, U (G x) = G (U x))
    (hM : ∀ s x, U (M s x) = M (!s) (U x))
    (hf : ∀ j, U (f j) = rootPhase N j • f j)
    (lam : ℂ) (i j : ℤ) (hne : difference lam f M u i j ≠ 0) :
    rootPhase N i = -rootPhase N j := by
  have h₀ := entry_exchange heq huniq hU hG hM hf lam false i j
  have h₁ := entry_exchange heq huniq hU hG hM hf lam true i j
  apply mul_right_cancel₀ hne
  unfold difference
  rw [mul_sub,mul_sub,h₀,h₁]
  simp only [Bool.not_false,Bool.not_true]
  ring

theorem full_parity (hN : 0 < N) (heq : Equation G f M u) (huniq : Unique G M)
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (hG : ∀ x, U (G x) = G (U x))
    (hM : ∀ s x, U (M s x) = M (!s) (U x))
    (hf : ∀ j, U (f j) = rootPhase N j • f j)
    (lam : ℂ) (i j : ℤ) (hne : difference lam f M u i j ≠ 0) :
    (∃ r : ℤ, i-j = (2*r+1)*(N:ℤ)) ∧ (N ≤ 2*i.natAbs ∨ N ≤ 2*j.natAbs) := by
  have h := selection heq huniq hU hG hM hf lam i j hne
  exact ⟨opposite_odd hN h,high_index hN h⟩

theorem source_half {a : ℝ} (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2)
    (s : Bool) (x : V) : ‖G (M s x)‖ ≤ ‖x‖/2 := by
  calc
    _ ≤ ‖G‖ * (a * ‖x‖) := (G.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (((M s).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))) (norm_nonneg _))
    _ = ‖G‖*a*‖x‖ := by ring
    _ ≤ (1/2)*‖x‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
    _ = _ := by ring

theorem unique_small {a : ℝ} (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2) :
    Unique G M := by
  intro s x hx
  have h := source_half hM hG s x
  rw [← hx] at h
  exact norm_eq_zero.mp (by linarith [norm_nonneg x])

theorem field_bound (heq : Equation G f M u) {a : ℝ}
    (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2)
    (s : Bool) (j : ℤ) : ‖u s j‖ ≤ 2*‖f j‖ := by
  have h : ‖u s j‖ ≤ ‖f j‖ + ‖G (M s (u s j))‖ :=
    (congrArg norm (heq s j)).trans_le (norm_add_le _ _)
  linarith [source_half hM hG s (u s j)]

theorem entry_bound (heq : Equation G f M u) {a : ℝ}
    (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2)
    (lam : ℂ) (s : Bool) (i j : ℤ) :
    ‖entry lam f M u s i j‖ ≤ 2*‖lam‖*a*‖f i‖*‖f j‖ := by
  have ha := (norm_nonneg _).trans (hM s)
  rw [entry,norm_mul]
  calc
    _ ≤ ‖lam‖ * (‖f i‖ * (a * (2*‖f j‖))) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (((M s).le_opNorm _).trans
          (mul_le_mul (hM s) (field_bound heq hM hG s j) (norm_nonneg _) ha))
          (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem difference_bound (heq : Equation G f M u) {a : ℝ}
    (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2)
    (lam : ℂ) (i j : ℤ) :
    ‖difference lam f M u i j‖ ≤ 4*‖lam‖*a*‖f i‖*‖f j‖ := by
  exact (norm_sub_le _ _).trans ((add_le_add
    (entry_bound heq hM hG lam false i j) (entry_bound heq hM hG lam true i j)).trans_eq
      (by ring))

theorem inverse_family [CompleteSpace V] (G : Operator V) (M : Bool → Operator V)
    {a : ℝ} (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2) :
    ∃ D : Bool → Operator V, ∀ s x, D s x = x + G (M s (D s x)) := by
  have hex (s : Bool) : ∃ D : Operator V, D = 1 + (G.comp (M s))*D := by
    let T := G.comp (M s)
    have ht : ‖T‖ < 1 := by
      have hh : ‖T‖ ≤ ‖G‖ * a :=
        (G.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hM s) (norm_nonneg _))
      linarith
    have hs : Summable (fun l : ℕ => T^l) := summable_geometric_of_norm_lt_one ht
    let D : Operator V := ∑' l : ℕ, T^l
    have hm : HasSum (fun l : ℕ => T^(l+1)) (T*D) := by
      simpa only [pow_succ',D] using hs.hasSum.mul_left T
    have h := hs.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one,pow_zero,hm.tsum_eq] at h
    exact ⟨D,h.symm⟩
  choose D hD using hex
  exact ⟨D,fun s x => congrArg (fun P : Operator V => P x) (hD s)⟩

/-- Existence can also be proved directly in the smallness regime. -/
theorem solve_volume [CompleteSpace V] {a : ℝ}
    (G : Operator V) (f : ℤ → V) (M : Bool → Operator V)
    (hM : ∀ s, ‖M s‖ ≤ a) (hG : ‖G‖*a ≤ 1/2) :
    ∃ u, Equation G f M u := by
  obtain ⟨D,hD⟩ := inverse_family G M hM hG
  exact ⟨fun s j => D s (f j),fun s j => hD s (f j)⟩

#print axioms phase_unit
#print axioms phase_cancel
#print axioms phase_power
#print axioms opposite_odd
#print axioms high_index
#print axioms rotate_field
#print axioms entry_exchange
#print axioms selection
#print axioms full_parity
#print axioms source_half
#print axioms unique_small
#print axioms field_bound
#print axioms entry_bound
#print axioms difference_bound
#print axioms inverse_family
#print axioms solve_volume

end Helmholtz.Optimality.AngularParity
end
