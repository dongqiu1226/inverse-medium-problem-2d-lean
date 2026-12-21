import HourAGraph
import NextA3Graph
import ShellPhysical
import EscapeIteration

/-! A uniform form of the long branch estimate in Section 4.
Individual steps may be chosen at unrelated positive scales below h.
The index of the medium, and hence its escape function, is held fixed. -/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph.Words
open Set MeasureTheory

def run (A : ℕ → L2Op) (f : Signal) : ℕ → Signal
  | 0 => f
  | n+1 => A n (run A f n)

variable {v : Plane → ℝ} {a b γ B ε : ℝ} {A : ℕ → L2Op}

def upper (v : Plane → ℝ) (t : ℝ) := {x | t < v x}

theorem measurable_upper (hv : Measurable v) (t : ℝ) : MeasurableSet (upper v t) :=
  measurableSet_lt measurable_const hv

/-- Only one bad rectangle per step. No partition of a level set into
bins, no smoothness of its boundary and no hypothesis on its measure. -/
theorem layer (hv : Measurable v) (hγ : 0 < γ) (hB : 0 ≤ B) (he : 0 ≤ ε)
    (cap : ∀ x, v x ≤ b) (f : Signal) (n : ℕ)
    (bd : ∀ j < n, ‖A j‖ ≤ B)
    (small : ∀ j < n, SmallRectangles v γ (A j).toLinearMap.toAddMonoidHom ε) :
    ‖run A f n‖ ≤ (B+1)^n * ‖f‖ ∧
    ‖mask (upper v (b-n*γ)) (measurable_upper hv _) (run A f n)‖ ≤
      (n:ℝ)*(B+1)^n*ε*‖f‖ := by
  induction n with
  | zero =>
    simp only [run,Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul]
    rw [mask_empty (measurable_upper hv b) (fun x => not_lt.mpr (cap x)),norm_zero]
    exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun j h => bd j (Nat.lt_succ_of_lt h))
      (fun j h => small j (Nat.lt_succ_of_lt h))
    have op (g : Signal) : ‖A n g‖ ≤ (B+1)*‖g‖ :=
      ((A n).le_opNorm g).trans (mul_le_mul_of_nonneg_right
        ((bd n (Nat.lt_succ_self n)).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
    constructor
    · rw [run,pow_succ',mul_assoc]
      exact (op _).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
    let X := upper v (b-((n+1:ℕ):ℝ)*γ)
    let Y := upper v (b-(n:ℝ)*γ)
    have hx : MeasurableSet X := measurable_upper hv _
    have hy : MeasurableSet Y := measurable_upper hv _
    let g := run A f n
    have low : ‖mask X hx (A n (mask Yᶜ hy.compl g))‖ ≤ ε*‖g‖ := by
      refine small n (Nat.lt_succ_self n) X Yᶜ hx hy.compl ?_ g
      intro x hxx y hyy
      change b-((n+1:ℕ):ℝ)*γ < v x at hxx
      change ¬ b-(n:ℝ)*γ < v y at hyy
      rw [Nat.cast_succ] at hxx
      linarith
    have high : ‖mask X hx (A n (mask Y hy g))‖ ≤
        (B+1)*((n:ℝ)*(B+1)^n*ε*‖f‖) :=
      (mask_norm X hx _).trans ((op _).trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    have split : g = mask Y hy g + mask Yᶜ hy.compl g := by
      rw [← mask_complement Y hy g]
      abel
    change ‖project X hx (A n g)‖ ≤ _
    rw [split,map_add,map_add]
    refine (norm_add_le _ _).trans ((add_le_add high
      (low.trans (mul_le_mul_of_nonneg_left h₁ he))).trans ?_)
    rw [Nat.cast_succ,pow_succ]
    nlinarith [show 0 ≤ B*((B+1)^n*ε*‖f‖) by positivity]

theorem product {L : ℕ} (hv : Measurable v) (hγ : 0 < γ) (hB : 0 ≤ B) (he : 0 ≤ ε)
    (bounds : ∀ x, v x ∈ Icc a b) (gap : b-a < (L:ℝ)*γ)
    (bd : ∀ j < L, ‖A j‖ ≤ B)
    (small : ∀ j < L, SmallRectangles v γ (A j).toLinearMap.toAddMonoidHom ε)
    (f : Signal) : ‖run A f L‖ ≤ (L:ℝ)*(B+1)^L*ε*‖f‖ := by
  have h := (layer hv hγ hB he (fun x => (bounds x).2) f L bd small).2
  have hu : upper v (b-L*γ) = univ :=
    eq_univ_of_forall fun x => (show b-L*γ < a by linarith).trans_le (bounds x).1
  have heq (X : Set Plane) (hx : MeasurableSet X) (e : X = univ) (u : Signal) :
      mask X hx u = u := by subst X; exact mask_all _
  rwa [heq _ _ hu] at h

/-- A common cutoff h₀ and constant for every choice of branches and
every scale sequence in (0,h]. The depth L precedes the decay order. -/
theorem indexed {I κ : Type*} [PseudoMetricSpace κ] {q L : ℕ}
    (code : I → κ) (A : I → ℝ → Fin q → L2Op) (G : Set (Triple κ)) (hk : IsCompact G)
    (w : κ → Plane → ℝ) (hw : Continuous (Function.uncurry w))
    {d : ℝ} (hγ : 0 < γ) (hB : 0 ≤ B) (hd : 0 < d)
    (bounds : ∀ i x, w i x ∈ Icc a b) (gap : b-a < (L:ℝ)*γ)
    (rise : ∀ p ∈ G, 4*γ ≤ gain w p)
    (bd : ∀ i, ∀ t : ℝ, 0 < t → t < d → ∀ j, ‖A i t j‖ ≤ B)
    (off : IndexedOffGraph code G A) (s : ℝ) (hs : 0 < s) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ t : ℕ → ℝ, (∀ j < L, t j ∈ Ioc (0:ℝ) h) → ∀ p : ℕ → Fin q, ∀ f : Signal,
      ‖run (fun j => A i (t j) (p j)) f L‖ ≤ C*h^s*‖f‖ := by
  obtain ⟨δ,hδ,buf⟩ := graph_buffer hk hw hγ rise
  obtain ⟨c,r,hc,hr,H⟩ := off δ hδ s hs
  refine ⟨(L:ℝ)*(B+1)^L*c+1,min d r,by positivity,by positivity,?_⟩
  intro i h hh hu t ht p f
  have hm : Measurable (w (code i)) := (hw.comp (continuous_const.prodMk continuous_id)).measurable
  have final : (L:ℝ)*(B+1)^L*(c*h^s)*‖f‖ ≤ ((L:ℝ)*(B+1)^L*c+1)*h^s*‖f‖ := by
    rw [← mul_assoc ((L:ℝ)*(B+1)^L) c]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) (norm_nonneg _)
  refine (product (A := fun j => A i (t j) (p j)) hm hγ hB
    (by positivity : 0 ≤ c*h^s) (bounds (code i)) gap
    (fun j hj => bd i _ (ht j hj).1 ((ht j hj).2.trans_lt (lt_min_iff.mp hu).1) (p j)) ?_ f).trans final
  intro j hj X Y hx hy hxy g
  have sep : Separated G δ (code i) X Y := fun x hx' y hy' =>
    buf (code i) x y (hxy x hx' y hy')
  have test := H i _ (ht j hj).1 ((ht j hj).2.trans_lt (lt_min_iff.mp hu).2) (p j)
    X Y hx hy sep g
  exact test.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (ht j hj).1.le (ht j hj).2 hs.le) hc.le) (norm_nonneg _))

#print axioms layer
#print axioms product
#print axioms indexed
end Helmholtz.Nontrapping.EscapeGraph.Words
end

/-! Products in the expansion of Proposition 4.1. The inverse, spatial
weight, sum over the full list of patches and the annular cutoff are
kept inside every factor. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory LongChain EscapeGraph

variable {I κ : Type*} [PseudoMetricSpace κ] {n q : ℕ}
    {T P : ℝ → Op} {D W : I → ℝ → Op} {L : I → ℝ → Fin n → Op}
    {ev : I → Signal → ℝ → ℝ} {a b C d K ρ : ℝ}
    {F : κ → Plane → ℝ} {γ : κ → ℝ}

theorem corrected_words (code : I → κ) (g : Graph F γ ρ)
    (patch : PatchFamily T P D W L ev a b C d) (hC : 0 < C) (hd : 0 < d)
    (late : LongTail code g.space L ρ) (inverse : LocalInverse D)
    (U : Fin q → ℝ → Op) (hK : 0 ≤ K) (bd : ∀ j t, ‖U j t‖ ≤ K)
    (locality : OffDiagonal U) :
    ∃ m : ℕ, 0 < m ∧ ∀ s : ℝ, 0 < s → ∃ H h₀ : ℝ, 0 < H ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ∀ t : ℕ → ℝ, (∀ j < m, t j ∈ Ioc (0:ℝ) h) →
        ∀ p : ℕ → Fin q, ∀ f : Signal,
        ‖Words.run (fun j =>
          (returnOp (D i (t j)) (W i (t j)) (L i (t j))).comp (U (p j) (t j))) f m‖
          ≤ H * h^s * ‖f‖ := by
  let R := fun i h => returnOp (D i h) (W i h) (L i h)
  have hr : ∀ i h, 0 < h → h < min d 1 → ‖R i h‖ ≤ patchK C n :=
    fun i h hh hu => ((patch.equation hC).1 i h hh hu).1
  have h₀ : 0 < min d 1 := by positivity
  have hB := patchK_pos hC n
  have off : IndexedOffGraph code g.space (fun i h j => (R i h).comp (U j h)) :=
    cutoff_indexed code g.space R U h₀ hB.le hK hr bd
      (reach_all_indexed (L := R) (patch.graph hC hd late.graph inverse)) locality
  obtain ⟨r,hr'⟩ := exists_nat_gt (4*g.bound)
  have gap : g.bound - -g.bound < ((r+1:ℕ):ℝ)*(1/2) := by
    rw [Nat.cast_succ]
    linarith
  refine ⟨r+1,Nat.succ_pos _,?_⟩
  intro s hs
  refine Words.indexed code (fun i h j => (R i h).comp (U j h)) g.space
    g.compact g.w g.continuous (by norm_num : (0:ℝ) < 1/2) (mul_nonneg hB.le hK)
    h₀ g.bounds gap g.rise ?_ off s hs
  intro i h hh hu j
  exact ((R i h).opNorm_comp_le (U j h)).trans
    (mul_le_mul (hr i h hh hu) (bd j h) (norm_nonneg _) hB.le)

#print axioms corrected_words
end Helmholtz.Nontrapping.ShellGain.Late
end
