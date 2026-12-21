import CnCut

/- Draft line 1037, the separation needed before Lemma 4.5.
Each parameter is allowed its own time of escape from each compact
set. The compact parameter space includes limiting media. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

abbrev Phase := Plane × Plane

def awayTimes (τ T : ℝ) : Set ℝ := {t | τ ≤ |t| ∧ |t| ≤ T}

theorem away_compact (τ T : ℝ) : IsCompact (awayTimes τ T) := by
  have hc : IsClosed (awayTimes τ T) :=
    (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
  exact isCompact_Icc.of_isClosed_subset hc
    (show awayTimes τ T ⊆ Icc (-T) T from fun _ ht => abs_le.mp ht.2)

def escapesFuture (F : ℝ → Phase → Phase) (z : Phase) : Prop :=
  ∀ R : ℝ, ∃ t₀ : ℝ, ∀ t ≥ t₀, R < ‖(F t z).1‖

theorem period_multiple {F : ℝ → Phase → Phase} {z : Phase} {t : ℝ}
    (hzero : F 0 z = z) (hadd : ∀ a b, F (a+b) z = F a (F b z))
    (hf : F t z = z) (j : ℕ) : F (j*t) z = z := by
  induction j with
  | zero => simpa using hzero
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,hadd,hf,ih]

theorem escape_no_period {F : ℝ → Phase → Phase} {z : Phase} {t : ℝ}
    (hzero : F 0 z = z) (hadd : ∀ a b, F (a+b) z = F a (F b z))
    (he : escapesFuture F z) (ht : 0 < |t|) : F t z ≠ z := by
  intro hf
  have hp : F |t| z = z := by
    rcases le_total 0 t with h|h
    · rwa [abs_of_nonneg h]
    have hu := hadd (-t) t
    rw [neg_add_cancel,hzero,hf] at hu
    rw [abs_of_nonpos h]
    exact hu.symm
  obtain ⟨T,hT⟩ := he ‖z.1‖
  obtain ⟨j,hj⟩ := exists_nat_gt (T/|t|)
  have hb := hT _ ((div_lt_iff₀ ht).mp hj).le
  rw [period_multiple hzero hadd hp j] at hb
  exact (lt_irrefl _) hb

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {F : ι → ℝ → Phase → Phase} {K : Set Phase} {τ T : ℝ}

set_option maxHeartbeats 600000 in
theorem return_gap (hc : IsCompact K) (hτ : 0 < τ)
    (hF : ContinuousOn (fun v : ι × ℝ × Phase => F v.1 v.2.1 v.2.2)
      (univ ×ˢ (awayTimes τ T ×ˢ K)))
    (hzero : ∀ i, ∀ z ∈ K, F i 0 z = z)
    (hadd : ∀ i, ∀ z ∈ K, ∀ a b, F i (a+b) z = F i a (F i b z))
    (he : ∀ i, ∀ z ∈ K, escapesFuture (F i) z) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, ∀ t ∈ awayTimes τ T, ∀ z ∈ K, d ≤ dist (F i t z) z := by
  let S : Set (ι × ℝ × Phase) := univ ×ˢ (awayTimes τ T ×ˢ K)
  let g := fun v : ι × ℝ × Phase => dist (F v.1 v.2.1 v.2.2) v.2.2
  have hs : IsCompact S := isCompact_univ.prod ((away_compact τ T).prod hc)
  have hg : ContinuousOn g S := by
    have hz : Continuous (fun v : ι × ℝ × Phase => v.2.2) := continuous_snd.comp continuous_snd
    simp only [g,dist_eq_norm]
    exact (hF.sub hz.continuousOn).norm
  have hp (v : ι × ℝ × Phase) (hv : v ∈ S) : 0 < g v :=
    dist_pos.mpr (escape_no_period (hzero _ _ hv.2.2) (hadd _ _ hv.2.2)
      (he _ _ hv.2.2) (hτ.trans_le hv.2.1.1))
  by_cases hn : S.Nonempty
  · obtain ⟨v,hv,hmin⟩ := hs.exists_isMinOn hn hg
    refine ⟨g v,hp v hv,?_⟩
    intro i t ht z hz
    change g v ≤ g (i,t,z)
    exact hmin (show (i,t,z) ∈ S from ⟨mem_univ _,ht,hz⟩)
  exact ⟨1,zero_lt_one,fun i t ht z hz => (hn ⟨(i,t,z),mem_univ _,ht,hz⟩).elim⟩

theorem cutoff_separated {d r : ℝ} {x y z : Phase} (hd : 0 < d)
    (hu : d ≤ dist y x) (hr : 0 ≤ r) (hs : r ≤ d/8)
    (hx : dist x z ≤ r) {w : Phase} (hw : dist w z ≤ r) : d/2 ≤ dist y w := by
  have h := dist_triangle w z x
  rw [dist_comm z x] at h
  linarith [dist_triangle y w x]

#print axioms away_compact
#print axioms period_multiple
#print axioms escape_no_period
#print axioms return_gap
#print axioms cutoff_separated
end Helmholtz.Paper.SmoothRows
end
