import Helmholtz.P1Sample

/-! Lemma 4.2, lines 845–891, C. The physical mesh is
L=max(1,⌈|t|/d⌉). The tolerance d is chosen before the order
of the nested-cutoff estimate. This treats t=0 at the same time. -/
noncomputable section
open Set Filter Helmholtz.P1Path Helmholtz.P1Sample
open scoped Topology
namespace Helmholtz.P1Polygon

def mesh (t d : ℝ) := max 1 ⌈|t|/d⌉₊

theorem mesh_bounds {t d T : ℝ} (ht : |t| ≤ T) (hd : 0 < d) (hd' : d ≤ 1) :
    0 < mesh t d ∧ |t| ≤ (mesh t d:ℝ)*d ∧ (mesh t d:ℝ)*d ≤ T+1 := by
  have hn : (0:ℕ) < mesh t d := Nat.succ_le_iff.mp (le_max_left _ _)
  refine ⟨hn,?_,?_⟩
  · exact (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  · have hn' : (mesh t d:ℝ) ≤ |t|/d + 1 := by
      unfold mesh
      rw [Nat.cast_max,Nat.cast_one]
      exact max_le (le_add_of_nonneg_left (by positivity))
        (Nat.ceil_lt_add_one (by positivity)).le
    have hmul := mul_le_mul_of_nonneg_right hn' hd.le
    rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at hmul
    exact hmul.trans (add_le_add ht hd')

def budget (T C : ℝ) (ω : ℝ → ℝ) (d : ℝ) : ℝ := (T+1)*C*(d + ω (C*d))

theorem mesh_small {ω : ℝ → ℝ} (ho : ContinuousAt ω 0) (hz : ω 0 = 0)
    (T C B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d ≤ 1 ∧ budget T C ω d ≤ 1 ∧
      7*budget T C ω d + 5*B*d ≤ δ := by
  have hcont : ContinuousAt (budget T C ω) 0 := by
    have h : ContinuousAt ω (C*0) := by simpa using ho
    exact continuousAt_const.mul (continuousAt_id.add
      (h.comp (continuousAt_const.mul continuousAt_id)))
  have hcont' : ContinuousAt (fun d => 7*budget T C ω d + 5*B*d) 0 :=
    (continuousAt_const.mul hcont).add (continuousAt_const.mul continuousAt_id)
  have h1 := hcont.eventually (gt_mem_nhds (show budget T C ω 0 < 1 by simp [budget,hz]))
  have h2 := hcont'.eventually (gt_mem_nhds
    (show 7*budget T C ω 0 + 5*B*0 < δ by simpa [budget,hz] using hδ))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    h1.filter_mono nhdsWithin_le_nhds,h2.filter_mono nhdsWithin_le_nhds] with d hd hd1 ha hb
  exact ⟨hd,le_of_lt hd1,le_of_lt ha,le_of_lt hb⟩

/-- Uniform exclusion of all discrete chains obeying (polygon).
All constants in the single-step residual are fixed independently of d.
The closed set S may encode joint constraints on time and both endpoints. -/
theorem exclude {Y : Phase → Phase} (hy : Continuous Y)
    {ω : ℝ → ℝ} (hw : Monotone ω) (ho : ContinuousAt ω 0) (hz : ω 0 = 0)
    {K : Set Phase} (hk : IsCompact K) {T B C : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ x ∈ K, ‖Y x‖ ≤ B)
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Y x-Y y‖ ≤ ω ‖x-y‖)
    {S : Set (ℝ × Phase × Phase)} (hs : IsClosed S)
    (sep : ∀ (t : ℝ) (u : ℝ → Phase), |t| ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, u s ∈ K) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (t • Y (u s)) (Icc 0 1) s) →
      (t,u 0,u 1) ∉ S) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → ∀ u : ℕ → Phase,
      (∀ k ≤ mesh t d, u k ∈ K) →
      (∀ k < mesh t d,
        ‖u (k+1) - u k - (t/(mesh t d:ℝ)) • Y (u k)‖ ≤ C*(d^2+d*ω (C*d))) →
      (t,u 0,u (mesh t d)) ∉ S := by
  have hmod : Monotone (fun r => T*ω r) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (hw h) hT
  obtain ⟨δ,hδ,hgap⟩ := no_chain hy hmod (continuousAt_const.mul ho)
    (by simp [hz]) hk T (T*B+1) hs sep
  filter_upwards [mesh_small ho hz T C B hδ] with d hd
  obtain ⟨hd,hd1,hη,hδ'⟩ := hd
  intro t ht u hK hstep
  let L := mesh t d
  obtain ⟨hl,hlo,hup⟩ := mesh_bounds ht hd hd1
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  let η := budget T C ω d
  have hω : 0 ≤ ω (C*d) := hz.ge.trans (hw (by positivity))
  have hη0 : 0 ≤ η := by unfold η budget; positivity
  let V := |t| * B + η
  have htime : |t| * B ≤ T*B := mul_le_mul_of_nonneg_right ht hB
  have vel (k : ℕ) (h : k ≤ L) : ‖t • Y (u k)‖ ≤ |t| * B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _ (hK k h)) (abs_nonneg t)
  have err (k : ℕ) (h : k < L) :
      ‖u (k+1)-u k-(1/(L:ℝ)) • (t • Y (u k))‖ ≤ η * (1/(L:ℝ)) := by
    rw [smul_smul,div_mul_eq_mul_div,one_mul]
    refine (hstep k h).trans ?_
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hp]
    unfold η budget
    have p : (L:ℝ)*d ≤ T+1 := hup
    linarith only [mul_le_mul_of_nonneg_right p
      (show 0 ≤ C*(d + ω (C*d)) by positivity)]
  have hV : 0 ≤ V := by unfold V; positivity
  refine hgap L hl u V t η ht hK hV (add_le_add htime hη) hη0 ?_ ?_ ?_ err ?_
  · have h₁ : |t| * B ≤ (L:ℝ)*d*B := mul_le_mul_of_nonneg_right hlo hB
    have h₂ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
    have h₃ : V*(1/(L:ℝ)) ≤ d*B+η := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]
      unfold V
      linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hη0]
    change 7*η+5*B*d ≤ δ at hδ'
    linarith only [hδ',h₃]
  · intro i hi j hj
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ht (hm _ (hK j hj) _ (hK i hi)) (norm_nonneg _) hT
  · intro k h
    have h₁ := norm_add_le (u (k+1)-u k-(1/(L:ℝ)) • (t • Y (u k)))
      ((1/(L:ℝ)) • (t • Y (u k)))
    rw [sub_add_cancel,norm_smul,Real.norm_of_nonneg (by positivity)] at h₁
    unfold V
    linarith only [h₁,err k h,mul_le_mul_of_nonneg_left (vel k h.le)
      (show 0 ≤ 1/(L:ℝ) by positivity)]
  · intro k h
    exact (vel k h).trans (le_add_of_nonneg_right hη0)

#print axioms mesh_bounds
#print axioms mesh_small
#print axioms exclude
end Helmholtz.P1Polygon
end

