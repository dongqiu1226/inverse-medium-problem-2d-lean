import ScArcLimit

/-!
Lemma 4.2, lines 884–889. The mesh is chosen from the
separated compact endpoints before choosing any rapid-decay
order. Compactness is used on the interpolants, uniformly up
to zero travel time.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [CompleteSpace V] [ProperSpace V]
variable {Y : V → V} {A B : Set V} {D : ℝ}

theorem limiting_connection (compact : ArcCompactness V)
    (hY : Continuous Y) (hA : IsClosed A) (hB : IsClosed B)
    {d ε : ℕ → ℝ} (hd : ∀ n, d n ∈ Ioc (0:ℝ) 1)
    (he : ∀ n, ε n ∈ Icc (0:ℝ) 1)
    (hd₀ : Tendsto d atTop (𝓝 0)) (he₀ : Tendsto ε atTop (𝓝 0))
    (c : ∀ n : ℕ, Chain Y A B D (d n) (ε n)) :
    ∃ T ∈ Icc (0:ℝ) D, ∃ X, IntegralArc Y T X ∧ X 0 ∈ A ∧ X 1 ∈ B := by
  let f := fun n ↦ chainCurve (c n)
  have hc : ∀ n, Continuous (f n) := fun _ ↦ polygon_continuous _ _
  have h0 (n : ℕ) : ‖f n 0‖ ≤ D := by
    unfold f
    rw [(chain_ends _).1]
    exact (c n).bounded _ (Nat.zero_le _)
  have hLip (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
      ‖f n t - f n s‖ ≤ chainLip D * (t-s) :=
    chain_lip (c n) (hd n) (he n) hs ht hst
  obtain ⟨φ,X,hφ,hX,hx⟩ := compact f hc D _ h0 hLip
  obtain ⟨T,ht,ψ,hψ,ht'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n ↦ (c (φ n)).T) (fun n ↦ (c (φ n)).time)
  let p := fun n ↦ φ (ψ n)
  have hp : Tendsto p atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hx' : ArcConvergence (fun n ↦ chainCurve (c (p n))) X := by
    intro e he'
    exact hψ.tendsto_atTop.eventually (hx e he')
  have ht'' : Tendsto (fun n ↦ (c (p n)).T) atTop (𝓝 T) := ht'
  have hArc := arc_of_chains (d := d ∘ p) (ε := ε ∘ p) (c := fun n ↦ c (p n)) hY
    (fun n ↦ hd _) (fun n ↦ he _) (hd₀.comp hp) (he₀.comp hp) ht ht'' hX hx'
  refine ⟨T,ht,X,hArc,?_,?_⟩
  · apply hA.mem_of_tendsto (convergence_eval hx' ⟨le_rfl,zero_le_one⟩)
    filter_upwards with n
    rw [(chain_ends _).1]
    exact (c (p n)).left
  · apply hB.mem_of_tendsto (convergence_eval hx' ⟨zero_le_one,le_rfl⟩)
    filter_upwards with n
    rw [(chain_ends _).2]
    exact (c (p n)).right

def Unconnected (Y : V → V) (A B : Set V) (D : ℝ) : Prop :=
  ∀ T ∈ Icc (0:ℝ) D, ∀ X, IntegralArc Y T X → X 0 ∈ A → X 1 ∉ B

theorem mesh_exclusion (compact : ArcCompactness V)
    (hY : Continuous Y) (hA : IsClosed A) (hB : IsClosed B)
    (hs : Unconnected Y A B D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ε : ℝ, 0 < d → d < δ → 0 ≤ ε → ε < δ →
      ¬Nonempty (Chain Y A B D d ε) := by
  by_contra! h
  let r := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr' (n : ℕ) : r n ≤ 1 :=
    one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (le_add_of_nonneg_left (by positivity)) |>.trans_eq (by norm_num)
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs' (n : ℕ) : ∃ d ε, 0 < d ∧ d < r n ∧ 0 ≤ ε ∧ ε < r n ∧
      Nonempty (Chain Y A B D d ε) := h _ (hr n)
  choose d ε hd hu he hv hc using hs'
  have hd₀ := squeeze_zero (fun n ↦ (hd n).le) (fun n ↦ (hu n).le) hr₀
  have he₀ := squeeze_zero he (fun n ↦ (hv n).le) hr₀
  obtain ⟨T,ht,X,hX,hx,hy⟩ := limiting_connection compact hY hA hB
    (fun n ↦ ⟨hd n,(hu n).le.trans (hr' n)⟩)
    (fun n ↦ ⟨he n,(hv n).le.trans (hr' n)⟩) hd₀ he₀
    (fun n ↦ Classical.choice (hc n))
  exact hs T ht X hX hx hy


theorem mesh_blocks_paths {ι : Type*} {d ε T : ℝ} {L : ℕ}
    (empty : ¬Nonempty (Chain Y A B D d ε)) (hl : 0 < L)
    (ht : T ∈ Icc 0 D) (hlow : T ≤ (L:ℝ)*d) (hupp : (L:ℝ)*d ≤ T+d)
    (center : ι → V) (hb : ∀ i, ‖center i‖ ≤ D)
    (hy : ∀ i, ‖Y (center i)‖ ≤ D)
    (i : ι) (h : reaches (fun j ↦ center j ∈ A)
      (fun p q ↦ retained Y d ε T L (center p) (center q)) L i) :
    center i ∉ B := by
  intro hi
  obtain ⟨p,hp,hs,he⟩ := path_of_reaches _ _ h
  exact empty ⟨⟨T,L,center ∘ p,hl,ht,hlow,hupp,hs,by simpa [hp] using hi,
    fun _ _ ↦ hb _,fun _ _ ↦ hy _,he⟩⟩

theorem separated_boxes {ι : Type*} [Fintype ι] {d ε T : ℝ}
    (empty : ¬Nonempty (Chain Y A B D d ε)) (hd : 0 < d)
    (ht : T ∈ Icc 0 D)
    (center : ι → V) (hb : ∀ i, ‖center i‖ ≤ D)
    (hy : ∀ i, ‖Y (center i)‖ ≤ D)
    {U I O : Op} {R : ι → Op} {K η : ℝ} (hk : 1 ≤ K) (he : 0 ≤ η)
    (hU : ‖U‖ ≤ 1) (hI : ‖I‖ ≤ K) (hR : ∀ i, ‖R i‖ ≤ K) (hO : ‖O‖ ≤ K)
    (hstart : ∀ i, center i ∉ A → ‖(R i).comp I‖ ≤ η)
    (hedge : ∀ i j, discardDist d ε <
      ‖center i - center j + (T/(steps T d:ℝ)) • Y (center j)‖ →
        ‖(R j).comp (U.comp (R i))‖ ≤ η)
    (hstop : ∀ i, center i ∉ B → ‖O.comp (R i)‖ ≤ η)
    (E : ℕ → Op) (hzero : E 0 = I)
    (hstep : ∀ j < steps T d, E (j+1) = U.comp (E j))
    (hlocal : ∀ j ≤ steps T d, ‖E j - (boxes R).comp (E j)‖ ≤ η) :
    ‖O.comp (E (steps T d))‖ ≤ K*growth ι K^(steps T d + 1)*η := by
  obtain ⟨hlow,hupp⟩ := steps_bounds ht.1 hd
  have hn := mesh_blocks_paths empty (steps_positive T d) ht hlow hupp center hb hy
  exact no_chain hk he hU hI hR hO hstart
    (fun i j h ↦ hedge _ _ (lt_of_not_ge h)) hstop hn E hzero hstep hlocal

#print axioms limiting_connection
#print axioms mesh_exclusion
#print axioms mesh_blocks_paths
#print axioms separated_boxes

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
