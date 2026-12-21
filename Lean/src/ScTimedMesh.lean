import ScSpectralBoxes

/-!
Lemma 4.2, lines 883–889. Preserve the closed relation
between both endpoints and the actual travel time in the
compactness step. In particular the flow can be separated
at long times even when the endpoints coincide at time zero.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [CompleteSpace V] [ProperSpace V]
variable {Y : V → V} {A B : Set V} {D : ℝ}

variable {S : Set (V × ℝ × V)}

theorem related_connection (compact : ArcCompactness V)
    (hY : Continuous Y) (hs : IsClosed S)
    {d ε : ℕ → ℝ} (hd : ∀ n, d n ∈ Ioc (0:ℝ) 1)
    (he : ∀ n, ε n ∈ Icc (0:ℝ) 1)
    (hd₀ : Tendsto d atTop (𝓝 0)) (he₀ : Tendsto ε atTop (𝓝 0))
    (c : ∀ n : ℕ, Chain Y A B D (d n) (ε n))
    (hrel : ∀ n, ((c n).z 0,(c n).T,(c n).z (c n).L) ∈ S) :
    ∃ T ∈ Icc (0:ℝ) D, ∃ X, IntegralArc Y T X ∧ (X 0,T,X 1) ∈ S := by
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
  refine ⟨T,ht,X,hArc,?_⟩
  have hleft := convergence_eval hx' (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have hright := convergence_eval hx' (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  apply hs.mem_of_tendsto (hleft.prodMk_nhds (ht''.prodMk_nhds hright))
  filter_upwards with n
  rw [(chain_ends _).1,(chain_ends _).2]
  exact hrel (p n)


def KeepTime (Y : V → V) (A B : Set V) (S : Set (V × ℝ × V)) (D d ε : ℝ) :=
  ∃ c : Chain Y A B D d ε, (c.z 0,c.T,c.z c.L) ∈ S

theorem timed_exclusion (compact : ArcCompactness V)
    (hY : Continuous Y) (hs : IsClosed S)
    (hno : ∀ T ∈ Icc (0:ℝ) D, ∀ X, IntegralArc Y T X → (X 0,T,X 1) ∉ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ε : ℝ, 0 < d → d < δ → 0 ≤ ε → ε < δ →
      ¬KeepTime Y A B S D d ε := by
  by_contra! h
  let r := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr' (n : ℕ) : r n ≤ 1 :=
    one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (le_add_of_nonneg_left (by positivity)) |>.trans_eq (by norm_num)
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs' (n : ℕ) : ∃ d ε, 0 < d ∧ d < r n ∧ 0 ≤ ε ∧ ε < r n ∧
      KeepTime Y A B S D d ε := h _ (hr n)
  choose d ε hd hu he hv hc using hs'
  have hd₀ := squeeze_zero (fun n ↦ (hd n).le) (fun n ↦ (hu n).le) hr₀
  have he₀ := squeeze_zero he (fun n ↦ (hv n).le) hr₀
  unfold KeepTime at hc
  choose c hrel using hc
  obtain ⟨T,ht,X,hX,hconn⟩ := related_connection compact hY hs
    (fun n ↦ ⟨hd n,(hu n).le.trans (hr' n)⟩)
    (fun n ↦ ⟨he n,(hv n).le.trans (hr' n)⟩) hd₀ he₀ c hrel
  exact hno T ht X hX hconn

theorem timed_blocks_paths {ι : Type*} {d ε T : ℝ} {L : ℕ}
    (empty : ¬KeepTime Y A B S D d ε)
    (joint : ∀ x ∈ A, ∀ y ∈ B, (x,T,y) ∈ S) (hl : 0 < L)
    (ht : T ∈ Icc 0 D) (hlow : T ≤ (L:ℝ)*d) (hupp : (L:ℝ)*d ≤ T+d)
    (center : ι → V) (hb : ∀ i, ‖center i‖ ≤ D)
    (hy : ∀ i, ‖Y (center i)‖ ≤ D)
    (i : ι) (h : reaches (fun j ↦ center j ∈ A)
      (fun p q ↦ retained Y d ε T L (center p) (center q)) L i) :
    center i ∉ B := by
  intro hi
  obtain ⟨p,hp,hs,he⟩ := path_of_reaches _ _ h
  have hb' : (center ∘ p) L ∈ B := by simpa [hp] using hi
  exact empty ⟨⟨T,L,center ∘ p,hl,ht,hlow,hupp,hs,hb',
    fun _ _ ↦ hb _,fun _ _ ↦ hy _,he⟩,joint _ hs _ hb'⟩


theorem timed_boxes {ι : Type*} [Fintype ι] {d ε T : ℝ}
    (empty : ¬KeepTime Y A B S D d ε)
    (joint : ∀ x ∈ A, ∀ y ∈ B, (x,T,y) ∈ S) (hd : 0 < d)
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
  have hn := timed_blocks_paths empty joint (steps_positive T d) ht hlow hupp center hb hy
  exact no_chain hk he hU hI hR hO hstart
    (fun i j h ↦ hedge _ _ (lt_of_not_ge h)) hstop hn E hzero hstep hlocal


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {σ h : ℝ} {U : ℝ → Op}
variable {ι : Type*} [Fintype ι] {T d ε K : ℝ}

theorem timed_spectral (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (empty : ¬KeepTime Y A B S D d ε)
    (joint : ∀ x ∈ A, ∀ y ∈ B, (x,T,y) ∈ S) (hd : 0 < d)
    (ht : T ∈ Icc 0 D) (center : ι → V)
    (hb : ∀ i, ‖center i‖ ≤ D) (hy : ∀ i, ‖Y (center i)‖ ≤ D)
    {I O : Op} {R : ι → Op} {η : ℝ} (hk : 1 ≤ K) (he : 0 ≤ η)
    (hI : ‖I‖ ≤ K) (hR : ∀ i, ‖R i‖ ≤ K) (hO : ‖O‖ ≤ K)
    (hstart : ∀ i, center i ∉ A → ‖(R i).comp I‖ ≤ η)
    (hedge : ∀ i j, discardDist d ε <
      ‖center i - center j + (T/(steps T d:ℝ)) • Y (center j)‖ →
        ‖(R j).comp ((U (T/steps T d)).comp (R i))‖ ≤ η)
    (hstop : ∀ i, center i ∉ B → ‖O.comp (R i)‖ ≤ η)
    (hlocal : ∀ s ∈ Icc 0 T,
      ‖(U s).comp I - (boxes R).comp ((U s).comp I)‖ ≤ η) :
    ‖O.comp ((U T).comp I)‖ ≤ boxCost ι K D d * η := by
  have hn := steps_positive T d
  have hbound (j : ℕ) (hj : j ≤ steps T d) :
      ‖sampled U I T (steps T d) j -
        (boxes R).comp (sampled U I T (steps T d) j)‖ ≤ η := by
    have ht' := ht.1
    have hl : 0 < (steps T d:ℝ) := by exact_mod_cast hn
    refine hlocal ((j:ℝ)*(T/steps T d)) ⟨by positivity,?_⟩
    have hj' : (j:ℝ) ≤ (steps T d:ℝ) := by exact_mod_cast hj
    refine (mul_le_mul_of_nonneg_right hj' (by positivity :
      0 ≤ T / (steps T d:ℝ))).trans_eq ?_
    field_simp
  have hx := timed_boxes empty joint hd ht center hb hy hk he
    (spectral_norm_one ev _) hI hR hO hstart hedge hstop
    (sampled U I T (steps T d)) (sample_zero ev _ _ _)
    (fun j _ ↦ sample_step ev _ _ _ _) hbound
  rw [sample_end _ _ _ hn] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (growth_one ι hk)
      (Nat.add_le_add_right (steps_uniform ht.2 hd) 1)) (by linarith)) he)

#print axioms related_connection
#print axioms timed_exclusion
#print axioms timed_blocks_paths
#print axioms timed_boxes
#print axioms timed_spectral

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
