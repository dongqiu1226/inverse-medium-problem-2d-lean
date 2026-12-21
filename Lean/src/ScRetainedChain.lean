import ScPolygonIntegral

/-!
Lemma 4.2, lines 880–889. A retained path with input in A
and terminal vertex in B. The mesh accounts for an arbitrary
bounded nonnegative time, including the one-cell regime T<d.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Y : V → V} {A B : Set V} {D d ε : ℝ}

structure Chain (Y : V → V) (A B : Set V) (D d ε : ℝ) where
  T : ℝ
  L : ℕ
  z : ℕ → V
  pos : 0 < L
  time : T ∈ Icc 0 D
  low : T ≤ (L:ℝ)*d
  high : (L:ℝ)*d ≤ T+d
  left : z 0 ∈ A
  right : z L ∈ B
  bounded : ∀ i ≤ L, ‖z i‖ ≤ D
  speed : ∀ i ≤ L, ‖Y (z i)‖ ≤ D
  edges : ∀ i < L, retained Y d ε T L (z i) (z (i+1))

def steps (T d : ℝ) := max 1 ⌈T/d⌉₊

theorem steps_positive (T d : ℝ) : 0 < steps T d :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem steps_bounds {T : ℝ} (ht : 0 ≤ T) (hd : 0 < d) :
    T ≤ (steps T d:ℝ)*d ∧ (steps T d:ℝ)*d ≤ T+d := by
  constructor
  · rw [← div_le_iff₀ hd]
    exact (Nat.le_ceil (T/d)).trans (by
      exact_mod_cast (show ⌈T/d⌉₊ ≤ steps T d from le_max_right _ _))
  · rw [← le_div_iff₀ hd,steps,Nat.cast_max,add_div,div_self hd.ne']
    exact max_le (by push_cast; linarith [div_nonneg ht hd.le])
      (Nat.ceil_lt_add_one (div_nonneg ht hd.le)).le

theorem path_of_reaches {ι : Type*} (start : ι → Prop) (edge : ι → ι → Prop)
    {n : ℕ} {i : ι} (h : reaches start edge n i) :
    ∃ p : ℕ → ι, p n = i ∧ start (p 0) ∧ ∀ j < n, edge (p j) (p (j+1)) := by
  induction n generalizing i with
  | zero => exact ⟨fun _ ↦ i,rfl,h,fun _ h' ↦ False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨j,hj,he⟩ := h
    obtain ⟨p,hp,hs,hstep⟩ := ih hj
    let q := fun k ↦ if k ≤ n then p k else i
    refine ⟨q,by simp [q],by simpa [q] using hs,?_⟩
    intro k hk
    by_cases hkn : k = n
    · subst k
      simpa [q,hp] using he
    · have h' : k < n := by omega
      simpa [q,h'.le,show k+1 ≤ n from h'] using hstep k h'

def chainLip (D : ℝ) := (D+1)*9 + D*D

def chainCurve (c : Chain Y A B D d ε) := polygon c.L c.z

theorem chain_ends (c : Chain Y A B D d ε) :
    chainCurve c 0 = c.z 0 ∧ chainCurve c 1 = c.z c.L := by
  exact ⟨by simpa [chainCurve,grid_zero] using polygon_node c.pos c.z (Nat.zero_le _),
    by simpa [chainCurve,grid_last c.pos] using polygon_node c.pos c.z (le_refl _)⟩

theorem chain_accumulated_le (c : Chain Y A B D d ε)
    (hd : d ∈ Icc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1) :
    accumulated d ε c.T ≤ (D+1)*9 :=
  mul_le_mul (add_le_add c.time.2 hd.2) (by linarith [hd.2,he.2])
    (by linarith [hd.1,he.1]) (by linarith [c.time.1,c.time.2])

theorem chain_lip (c : Chain Y A B D d ε) (hd : d ∈ Ioc (0:ℝ) 1)
    (he : ε ∈ Icc (0:ℝ) 1) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    ‖chainCurve c t - chainCurve c s‖ ≤ chainLip D * (t-s) := by
  have hD := c.time.1.trans c.time.2
  refine (retained_lipschitz c.pos hd.1 he.1 c.time.1 c.high c.edges
    c.speed hs ht hst).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add
    (chain_accumulated_le c ⟨hd.1.le,hd.2⟩ he) (mul_le_mul_of_nonneg_right c.time.2 hD))
    (sub_nonneg.mpr hst)


theorem chain_spacing (c : Chain Y A B D d ε)
    (hd : d ∈ Ioc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1) (i : ℕ) (hi : i < c.L) :
    ‖c.z (i+1) - c.z i‖ ≤ d*(9+D) := by
  have hD := c.time.1.trans c.time.2
  have h := c.edges i hi
  let v := (c.T/c.L) • Y (c.z (i+1))
  have hv : ‖v‖ ≤ d*D := by
    have hp : (0:ℝ) < c.L := by exact_mod_cast c.pos
    rw [show v = (c.T/c.L) • Y (c.z (i+1)) by rfl,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (div_nonneg c.time.1 hp.le)]
    have ht : c.T/c.L ≤ d := (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact c.low)
    exact mul_le_mul ht (c.speed _ hi) (norm_nonneg _) hd.1.le
  have hu : discardDist d ε ≤ d*9 := by
    unfold discardDist
    nlinarith [hd.1,hd.2,he.2]
  have hx : ‖c.z i - c.z (i+1) + v‖ ≤ discardDist d ε := h
  have heq : c.z (i+1) - c.z i = v - (c.z i - c.z (i+1) + v) := by abel
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add hv (hx.trans hu)).trans_eq (by ring))

theorem chain_cell_velocity (c : Chain Y A B D d ε)
    (hd : d ∈ Ioc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1)
    {δ u T : ℝ} (hδ : 0 ≤ δ) (ht : T ∈ Icc (0:ℝ) D)
    (ht' : |c.T - T| ≤ δ) (hd' : d ≤ δ) (he' : ε ≤ δ)
    (i : ℕ) (hi : i < c.L)
    (X : ℝ → V) (hy : ‖Y (c.z (i+1)) - Y (X u)‖ ≤ δ) :
    ‖velocity c.L c.z i - T • Y (X u)‖ ≤ 12*(D+1)*δ := by
  have hD := ht.1.trans ht.2
  let y := Y (c.z (i+1))
  have ha : ‖velocity c.L c.z i - c.T • y‖ ≤ (D+1)*(9*δ) := by
    refine (edge_velocity c.pos hd.1 he.1 c.high (c.edges _ hi)).trans ?_
    exact mul_le_mul (add_le_add c.time.2 hd.2) (by linarith)
      (by linarith [hd.1,he.1]) (by positivity)
  have hb : ‖(c.T-T) • y‖ ≤ δ*D := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ht' (c.speed (i+1) hi) (norm_nonneg _) hδ
  have hc : ‖T • (y - Y (X u))‖ ≤ D*δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_mul ht.2 hy (norm_nonneg _) hD
  have hsplit : velocity c.L c.z i - T • Y (X u) =
      (velocity c.L c.z i - c.T • y) + ((c.T-T) • y + T • (y - Y (X u))) := by
    rw [sub_smul,smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add ha
    ((norm_add_le _ _).trans (add_le_add hb hc))).trans ?_)
  nlinarith [mul_nonneg hD hδ]

#print axioms steps_positive
#print axioms steps_bounds
#print axioms path_of_reaches
#print axioms chain_ends
#print axioms chain_accumulated_le
#print axioms chain_lip
#print axioms chain_spacing
#print axioms chain_cell_velocity

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
