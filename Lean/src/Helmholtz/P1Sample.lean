import Helmholtz.P1Grid

/-! Lemma 4.2, C, lines 884–891. Take the left grid sample instead
of interpolating linearly. A term V/L in the error is essential since
a one-cell mesh is permitted when the total travel time tends to zero. -/
noncomputable section
open Helmholtz.P1Path Helmholtz.P1Grid Helmholtz.P1Mesh Set
namespace Helmholtz.P1Sample

def cell (L : ℕ) (s : ℝ) := min L ⌊s*L⌋₊

theorem rounded {L : ℕ} (hl : 0 < L) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ s - tick L (cell L s) ∧ s - tick L (cell L s) ≤ 1/(L:ℝ) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have hb : ⌊s*L⌋₊ ≤ L := Nat.floor_le_of_le
    (mul_le_of_le_one_left hp.le hs.2)
  unfold tick cell
  rw [min_eq_right hb]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hs.1 hp.le)))
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp, add_comm]
    exact (Nat.lt_floor_add_one _).le

theorem comparison {V M η τ e : ℝ} (hV : 0 ≤ V) (hVM : V ≤ M) (hη : 0 ≤ η)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (he : 0 ≤ e)
    (p q : Phase) {σ : ℝ} (hs : 0 ≤ σ) (hd : σ ≤ τ+e)
    (hp : ‖p‖ ≤ 2*V*σ) (hq : ‖q‖ ≤ V * e)
    {ω : ℝ → ℝ} (hw : Monotone ω) (ho : ω 0 = 0)
    (hl : ‖p‖ ≤ (η + ω (V*σ))*σ) :
    ‖p + q‖ ≤ 2*ω (2*M*τ) * τ + (2*η + 5*V*e) := by
  have hm : 0 ≤ M := hV.trans hVM
  have hpos : 0 ≤ ω (2*M*τ) := ho.ge.trans (hw (by positivity))
  refine (norm_add_le _ _).trans ?_
  rcases le_total σ (2*τ) with h | h
  · have harg : V*σ ≤ 2*M*τ := by
      exact (mul_le_mul hVM h hs hm).trans_eq (by ring)
    have hloc := hl.trans (mul_le_mul (add_le_add_right (hw harg) η)
      h hs (add_nonneg hη hpos))
    linarith only [hloc,hq,mul_nonneg hV he,mul_le_of_le_one_right hη hτ1]
  · have hsmall : σ ≤ 2*e := by linarith
    linarith only [hp,hq,mul_le_mul_of_nonneg_left hsmall hV,hη,mul_nonneg hpos hτ]

/-- A sampled trajectory has the same endpoints as the finite chain.
The estimate handles either sign of t. -/
theorem sample_controls {L : ℕ} (hl : 0 < L) (u : ℕ → Phase) (Y : Phase → Phase)
    {V t η M : ℝ} {ω : ℝ → ℝ} (hw : Monotone ω) (ho : ω 0 = 0)
    (hc : ∀ i ≤ L, ∀ j ≤ L, ‖t • Y (u j) - t • Y (u i)‖ ≤ ω ‖u j-u i‖)
    (hs : ∀ k < L, ‖u (k+1) - u k‖ ≤ V * (1/(L:ℝ)))
    (he : ∀ k < L, ‖u (k+1) - u k - (1/(L:ℝ)) • (t • Y (u k))‖ ≤ η * (1/(L:ℝ)))
    (hy : ∀ k ≤ L, ‖t • Y (u k)‖ ≤ V)
    (hv : 0 ≤ V) (hm : V ≤ M) (ha : 0 ≤ η) :
    (t,fun s => u (cell L s)) ∈ controls Y (fun τ => 2*ω (2*M*τ))
      (2*η + 5*V*(1/(L:ℝ))) := by
  intro a hA b hB
  let i := cell L a
  let j := cell L b
  let w := t • Y (u i)
  let d := tick L j - tick L i
  let e := 1/(L:ℝ)
  have hi : i ≤ L := min_le_left _ _
  have hj : j ≤ L := min_le_left _ _
  have hw' : ‖w‖ ≤ V := hy i hi
  have hdiff : |d - (b-a)| ≤ e := by
    have h1 := rounded hl hA
    have h2 := rounded hl hB
    unfold d i j e
    rw [abs_le]
    constructor <;> linarith
  have hd : |d| ≤ |b-a| + e := by
    have h := abs_add_le (d-(b-a)) (b-a)
    rw [sub_add_cancel] at h
    linarith
  have hτ : |b-a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hA.1,hA.2,hB.1,hB.2]
  let p := u j - u i - d • w
  let q := (d-(b-a)) • w
  have hq : ‖q‖ ≤ V * e := by
    unfold q
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul hw' hdiff (abs_nonneg _) hv
  have hp : ‖p‖ ≤ 2*V*|d| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have hs' : ‖u j-u i‖ ≤ V*|d| := speed u hs hi hj
    linarith only [hs',mul_le_mul_of_nonneg_left hw' (abs_nonneg d)]
  have hi' : u j - u i - (b-a) • w = p+q := by
    unfold p q
    rw [sub_smul d (b-a)]
    abel
  change ‖u j - u i - (b-a) • w‖ ≤ 2*ω (2*M*‖b-a‖) * ‖b-a‖ + _
  rw [hi',Real.norm_eq_abs]
  exact comparison hv hm ha (abs_nonneg _) hτ (by unfold e; positivity)
    p q (abs_nonneg d) hd hp hq hw ho (local_error u Y hw hc hs he hi hj hv)

/-- No fine chain can connect the two supports. The error budget
involves the total scaled displacement divided by L, so L=1 remains
allowed for t→0. The threshold is independent of the tube order N. -/
theorem no_chain {Y : Phase → Phase} (hy : Continuous Y)
    {ω : ℝ → ℝ} (hw : Monotone ω) (ho : ContinuousAt ω 0) (hz : ω 0 = 0)
    {K : Set Phase} (hk : IsCompact K) (T M : ℝ)
    {S : Set (ℝ × Phase × Phase)} (hs : IsClosed S)
    (sep : ∀ (t : ℝ) (u : ℝ → Phase), |t| ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, u s ∈ K) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (t • Y (u s)) (Icc 0 1) s) →
      (t,u 0,u 1) ∉ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, 0 < L → ∀ (u : ℕ → Phase) (V t η : ℝ),
      |t| ≤ T → (∀ k ≤ L, u k ∈ K) → 0 ≤ V → V ≤ M → 0 ≤ η →
      2*η + 5*V*(1/(L:ℝ)) ≤ δ →
      (∀ i ≤ L, ∀ j ≤ L, ‖t • Y (u j) - t • Y (u i)‖ ≤ ω ‖u j-u i‖) →
      (∀ k < L, ‖u (k+1) - u k‖ ≤ V * (1/(L:ℝ))) →
      (∀ k < L, ‖u (k+1) - u k - (1/(L:ℝ)) • (t • Y (u k))‖ ≤ η * (1/(L:ℝ))) →
      (∀ k ≤ L, ‖t • Y (u k)‖ ≤ V) → (t,u 0,u L) ∉ S := by
  have hc : ContinuousAt (fun τ => 2*ω (2*M*τ)) 0 := by
    have h : ContinuousAt ω (2*M*0) := by simpa using ho
    exact continuousAt_const.mul (h.comp (continuousAt_const.mul continuousAt_id))
  obtain ⟨δ,hd,hgap⟩ := mesh_gap hy hc (by simp [hz]) hk T hs sep
  refine ⟨δ,hd,?_⟩
  intro L hl u V t η ht hK hv hm ha hb hmod hspeed hstep hvel hend
  have he : (t,u (cell L 0),u (cell L 1)) ∈ S := by simpa [cell] using hend
  apply hgap t (fun s => u (cell L s)) ht (fun s => hK _ (min_le_left _ _)) he
  intro a ha' b hb'
  exact (sample_controls hl u Y hw hz hmod hspeed hstep hvel hv hm ha
    a ha' b hb').trans (add_le_add_right hb _)

#print axioms no_chain

#print axioms rounded
#print axioms comparison
#print axioms sample_controls
end Helmholtz.P1Sample
end

