import ScRetainedChain

/-!
Lemma 4.2, lines 883–889. Passage from uniform convergence
to the true continuous-time integral equation. The number of
vertices is not assumed to tend to infinity. The estimates
cover T=0 as well.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [CompleteSpace V] [ProperSpace V]

def IntegralArc (Y : V → V) (T : ℝ) (X : ℝ → V) : Prop :=
  Continuous X ∧ ∀ t ∈ Icc (0:ℝ) 1,
    X t = X 0 + ∫ s in (0:ℝ)..t, T • Y (X s)

def ArcConvergence (x : ℕ → ℝ → V) (X : ℝ → V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, ‖x n t - X t‖ < ε

/-- Ordinary Arzelà–Ascoli for uniformly Lipschitz functions on
the fixed interval. The limit may be extended constantly past
both endpoints. The functions need not solve any dynamics. -/
def ArcCompactness (V : Type*) [NormedAddCommGroup V] : Prop :=
  ∀ x : ℕ → ℝ → V, (∀ n, Continuous (x n)) → ∀ D K : ℝ,
    (∀ n, ‖x n 0‖ ≤ D) →
    (∀ n, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
      ‖x n t - x n s‖ ≤ K*(t-s)) →
    ∃ (φ : ℕ → ℕ) (X : ℝ → V), StrictMono φ ∧ Continuous X ∧
      ArcConvergence (fun n ↦ x (φ n)) X

variable {Y : V → V} {A B : Set V} {D T : ℝ} {d ε : ℕ → ℝ} {X : ℝ → V}
variable {c : ∀ n : ℕ, Chain Y A B D (d n) (ε n)}

theorem convergence_eval {x : ℕ → ℝ → V} (h : ArcConvergence x X)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Tendsto (fun n ↦ x n t) atTop (𝓝 (X t)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [h e he] with n hn
  rw [dist_eq_norm]
  exact hn t ht

theorem compact_modulus (hc : Continuous Y) (D : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ u v, ‖u‖ ≤ D → ‖u-v‖ < r → ‖Y u - Y v‖ ≤ e := by
  have hk := isCompact_closedBall (0:V) (D+1)
  have hu := hk.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨r,hr,hb⟩ := Metric.uniformContinuousOn_iff.mp hu e he
  refine ⟨min r 1,by positivity,?_⟩
  intro u v hu' hv
  obtain ⟨hv',hv''⟩ := lt_min_iff.mp hv
  have hm : ‖v‖ ≤ D+1 := by
    have h := norm_le_norm_sub_add v u
    rw [norm_sub_rev] at h
    linarith
  have ha : u ∈ Metric.closedBall (0:V) (D+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  have hb' : v ∈ Metric.closedBall (0:V) (D+1) := by simpa [Metric.mem_closedBall] using hm
  have ht := hb u ha v hb' (by simpa [dist_eq_norm] using hv')
  simpa [dist_eq_norm] using ht.le


theorem velocity_uniform_limit (hY : Continuous Y)
    (hd : ∀ n, d n ∈ Ioc (0:ℝ) 1) (he : ∀ n, ε n ∈ Icc (0:ℝ) 1)
    (hd₀ : Tendsto d atTop (𝓝 0)) (he₀ : Tendsto ε atTop (𝓝 0))
    (ht : T ∈ Icc 0 D) (ht' : Tendsto (fun n ↦ (c n).T) atTop (𝓝 T))
    (hx : ArcConvergence (fun n ↦ chainCurve (c n)) X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i < (c n).L,
      ∀ u ∈ Icc (grid (c n).L i) (grid (c n).L (i+1)),
      ‖velocity (c n).L (c n).z i - T • Y (X u)‖ ≤ 12*(D+1)*δ := by
  obtain ⟨r,hr,hmod⟩ := compact_modulus hY D hδ
  have hs : Tendsto (fun n ↦ d n*(9+D)) atTop (𝓝 0) := by
    simpa using hd₀.mul_const (9+D)
  filter_upwards [hd₀.eventually (gt_mem_nhds hδ),he₀.eventually (gt_mem_nhds hδ),
    Metric.tendsto_nhds.mp ht' δ hδ,hs.eventually (gt_mem_nhds (half_pos hr)),
    hx _ (half_pos hr)] with n hn hn' ht'' hstep hx'
  intro i hi u hu
  rw [Real.dist_eq] at ht''
  refine chain_cell_velocity (c n) (hd n) (he n) hδ.le ht ht''.le hn.le hn'.le i hi X ?_
  have hb := chain_spacing (c n) (hd n) (he n)
  have hi' := cell_right (c n).pos hb hi hu
  have hleft := (grid_unit (c n).pos hi.le).1.trans hu.1
  have hright := hu.2.trans (grid_unit (c n).pos (show i+1 ≤ (c n).L from hi)).2
  have hxc := hx' u ⟨hleft,hright⟩
  refine hmod _ _ ((c n).bounded (i+1) hi) ?_
  have ht1 : ‖(c n).z (i+1) - chainCurve (c n) u‖ < r/2 := by
    rw [norm_sub_rev]
    exact hi'.trans_lt hstep
  have ht2 := dist_triangle ((c n).z (i+1)) (chainCurve (c n) u) (X u)
  simp only [dist_eq_norm] at ht2
  linarith

theorem arc_of_chains (hY : Continuous Y)
    (hd : ∀ n, d n ∈ Ioc (0:ℝ) 1) (he : ∀ n, ε n ∈ Icc (0:ℝ) 1)
    (hd₀ : Tendsto d atTop (𝓝 0)) (he₀ : Tendsto ε atTop (𝓝 0))
    (ht : T ∈ Icc 0 D) (ht' : Tendsto (fun n ↦ (c n).T) atTop (𝓝 T))
    (hc : Continuous X) (hx : ArcConvergence (fun n ↦ chainCurve (c n)) X) :
    IntegralArc Y T X := by
  refine ⟨hc,?_⟩
  intro t hu
  let F := fun s ↦ T • Y (X s)
  have hF : Continuous F := continuous_const.smul (hY.comp hc)
  have hlim : Tendsto (fun n ↦ ‖trajectoryError (chainCurve (c n)) F ((c n).z 0) t‖)
      atTop (𝓝 ‖trajectoryError X F (X 0) t‖) := by
    have h₁ := convergence_eval hx hu
    have h₂ := convergence_eval hx (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    have heq : ∀ n, chainCurve (c n) 0 = (c n).z 0 := fun n ↦ (chain_ends (c n)).1
    simp only [heq] at h₂
    exact ((h₁.sub h₂).sub_const _).norm
  have hz : ‖trajectoryError X F (X 0) t‖ ≤ 0 := by
    by_contra! hpos
    let e := ‖trajectoryError X F (X 0) t‖
    have hD := ht.1.trans ht.2
    have hscale : 0 < 24*(D+1) := by positivity
    let δ := e / (24*(D+1))
    have hδ : 0 < δ := div_pos hpos hscale
    have hsmall : e ≤ 12*(D+1)*δ := by
      apply le_of_tendsto hlim
      filter_upwards [velocity_uniform_limit hY hd he hd₀ he₀ ht ht' hx hδ] with n hn
      exact (polygon_defect (c n).pos hF hn hu).trans
        (mul_le_of_le_one_right (by positivity) hu.2)
    have hcancel : 24*(D+1)*δ = e := by
      unfold δ
      field_simp
    change 0 < e at hpos
    linarith
  have heq := norm_le_zero_iff.mp hz
  unfold trajectoryError at heq
  rw [sub_eq_zero] at heq
  change X t = X 0 + ∫ s in (0:ℝ)..t, F s
  rw [← heq]
  abel

#print axioms convergence_eval
#print axioms compact_modulus
#print axioms velocity_uniform_limit
#print axioms arc_of_chains

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
