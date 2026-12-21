import UniformTaylor

/- Section 2 and Appendix A. Extract a subsequence on a countable
dense set. Both coordinates of the first jet take values in one fixed
compact ball. No compactness of the whole coefficient class is used. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

abbrev FirstJet := ℝ × (Plane →L[ℝ] ℝ)
def evalJet (m : Plane → ℝ) (x : Plane) : FirstJet := (m x,fderiv ℝ m x)

variable {m : Plane → ℝ} {C : ℝ}

theorem Coefficient.jet_bound (hm : Coefficient m C) (x : Plane) :
    evalJet m x ∈ closedBall (0:FirstJet) C := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (by
    change ‖m x‖ ≤ C
    rw [Real.norm_eq_abs,abs_of_pos (hm.pos x)]
    exact hm.upper x) (hm.grad x)

theorem Coefficient.jet_dist (hm : Coefficient m C) (x y : Plane) :
    dist (evalJet m x) (evalJet m y) ≤ C*dist x y := by
  rw [dist_eq_norm,dist_eq_norm,Prod.norm_def]
  refine max_le ?_ (hm.lip x y)
  change ‖m x-m y‖ ≤ _
  rw [Real.norm_eq_abs]
  exact hm.space x y

theorem sampled_jets {f : ℕ → Plane → ℝ} (hm : ∀ i, Coefficient (f i) C)
    (d : ℕ → Plane) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, CauchySeq (fun i => evalJet (f (σ i)) (d j)) := by
  let S := closedBall (0:FirstJet) C
  have hk : IsCompact S := isCompact_closedBall _ _
  let v := fun i j => evalJet (f i) (d j)
  have hv (i : ℕ) : v i ∈ Set.pi (univ : Set ℕ) (fun _ => S) :=
    fun j _ => (hm i).jet_bound (d j)
  obtain ⟨a,_,σ,hσ,ha⟩ :=
    (isCompact_univ_pi (fun _ : ℕ => hk)).tendsto_subseq hv
  refine ⟨σ,hσ,fun j => ?_⟩
  exact (tendsto_pi_nhds.mp ha j).cauchySeq

theorem dense_jet_limit {f : ℕ → Plane → ℝ} (hm : ∀ i, Coefficient (f i) C)
    {d : ℕ → Plane} (hd : DenseRange d)
    (hc : ∀ j, CauchySeq (fun i => evalJet (f i) (d j))) (x : Plane) :
    ∃ p : FirstJet, Tendsto (fun i => evalJet (f i) x) atTop (𝓝 p) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hp := (hm 0).cp
  obtain ⟨j,hj⟩ := hd.exists_dist_lt x (by positivity : 0 < ε/(4*C))
  have hb (i : ℕ) : dist (evalJet (f i) x) (evalJet (f i) (d j)) < ε/4 := by
    apply lt_of_le_of_lt ((hm i).jet_dist _ _)
    linarith [(lt_div_iff₀ (by positivity : 0 < 4*C)).mp hj]
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc j) (ε/2) (by positivity)
  refine ⟨N,?_⟩
  intro i hi k hk
  have ha := dist_triangle (evalJet (f i) x) (evalJet (f i) (d j)) (evalJet (f k) x)
  have hc' := dist_triangle (evalJet (f i) (d j)) (evalJet (f k) (d j)) (evalJet (f k) x)
  have ht := hb k
  rw [dist_comm] at ht
  have hmid : dist (evalJet (f i) (d j)) (evalJet (f k) (d j)) < ε/2 :=
    hN i hi k hk
  linarith [hb i]

#print axioms Coefficient.jet_bound
#print axioms Coefficient.jet_dist
#print axioms sampled_jets
#print axioms dense_jet_limit
end Helmholtz.Concentration.Virial
end
