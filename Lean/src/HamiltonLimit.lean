import ExteriorMotion

/- Passage to the limit for C¹ convergence of bounded C¹,¹ media. The
limiting trajectory is constructed from its limiting data. Neither
the convergence of trajectories nor conservation in the limit is an
additional hypothesis. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

def convergesC1 (f : ℕ → Plane → ℝ) (m : Plane → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, C1Close (f i) m δ

def compactC1 (S : Set (Plane → ℝ)) : Prop :=
  ∀ f : ℕ → Plane → ℝ, (∀ i, f i ∈ S) →
    ∃ m ∈ S, ∃ σ : ℕ → ℕ, StrictMono σ ∧ convergesC1 (fun i => f (σ i)) m

variable {m : Plane → ℝ} {f : ℕ → Plane → ℝ} {C : ℝ}

theorem convergesC1.restrict (h : convergesC1 f m) {σ : ℕ → ℕ}
    (hs : StrictMono σ) : convergesC1 (fun i => f (σ i)) m :=
  fun δ hδ => hs.tendsto_atTop.eventually (h δ hδ)

theorem convergesC1.evaluate (h : convergesC1 f m) (hm : Continuous m)
    {x : ℕ → Plane} {y : Plane} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun i => f i (x i)) atTop (𝓝 (m y)) := by
  have hv : Tendsto (fun i => m (x i)) atTop (𝓝 (m y)) :=
    (hm.tendsto y).comp hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),
    Metric.tendsto_nhds.mp hv (ε/2) (by positivity)] with i hi hu
  have ha : dist (f i (x i)) (m (x i)) ≤ ε/2 := by
    rw [Real.dist_eq]
    exact (hi (x i)).1
  exact lt_of_le_of_lt (dist_triangle _ (m (x i)) _) (by linarith)

theorem energy_limit (h : convergesC1 f m) (hm : Coefficient m C)
    {a : ℕ → Plane × Plane} {p : Plane × Plane} (ha : Tendsto a atTop (𝓝 p))
    (he : ∀ i, ‖(a i).2‖^2 = f i (a i).1) : ‖p.2‖^2 = m p.1 := by
  have h₁ := h.evaluate hm.diff.continuous (continuous_fst.continuousAt.tendsto.comp ha)
  have h₂ : Tendsto (fun i => ‖(a i).2‖^2) atTop (𝓝 (‖p.2‖^2)) := (continuous_snd.continuousAt.tendsto.comp ha).norm.pow 2
  exact tendsto_nhds_unique (h₂.congr' (Eventually.of_forall he)) h₁

theorem path_limit (h : convergesC1 f m) (hm : Coefficient m C)
    (hf : ∀ i, Coefficient (f i) C)
    {X P : ℕ → ℝ → Plane} {Y Q : ℝ → Plane}
    (hx : ∀ i, solves (f i) (X i) (P i)) (hy : solves m Y Q)
    (he : ∀ i, energy (f i) (X i) (P i) 0 = 1) (hk : energy m Y Q 0 = 1)
    (ha : Tendsto (fun i => (X i 0,P i 0)) atTop (𝓝 (Y 0,Q 0))) (t : ℝ) :
    Tendsto (fun i => (X i t,P i t)) atTop (𝓝 (Y t,Q t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let E := Real.exp (rate C*|t|)
  have hE : 0 < E := Real.exp_pos _
  have hl := loss_pos hm.cp.le
  let δ := ε / (4*E*loss C)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h δ hd, Metric.tendsto_nhds.mp ha (ε/(4*E))
    (by positivity)] with i hi hu
  rw [dist_eq_norm] at hu ⊢
  apply lt_of_le_of_lt (hamilton_stability (hf i) hm hd.le hi (hx i) hy (he i) hk t)
  have hd' : loss C*δ = ε/(4*E) := by unfold δ; field_simp
  rw [hd']
  change 2*(‖(X i 0,P i 0)-(Y 0,Q 0)‖ + ε/(4*E))*E < ε
  have h₁ := mul_lt_mul_of_pos_right hu hE
  have hv : ε/(4*E)*E = ε/4 := by field_simp
  linarith

set_option maxHeartbeats 800000 in
theorem trapped_limit {R : ℝ} (h : convergesC1 f m) (hm : Coefficient m C)
    (hf : ∀ i, Coefficient (f i) C)
    {X P : ℕ → ℝ → Plane}
    (hx : ∀ i, solves (f i) (X i) (P i))
    (he : ∀ i, energy (f i) (X i) (P i) 0 = 1)
    {p : Plane × Plane} (ha : Tendsto (fun i => (X i 0,P i 0)) atTop (𝓝 p))
    (ht : ∀ t : ℝ, 0 ≤ t → ∀ᶠ i in atTop, ‖X i t‖ ≤ R) :
    ∃ Y Q : ℝ → Plane, solves m Y Q ∧ energy m Y Q 0 = 1 ∧
      ∀ t : ℝ, 0 ≤ t → ‖Y t‖ ≤ R := by
  have hu : ‖p.2‖^2 = m p.1 := energy_limit h hm ha
    (fun i => momentum_square (hf i).diff (hf i).pos (hx i) (he i) 0)
  obtain ⟨Y,Q,hy,hq,hs,hk⟩ := hamilton_exists hm p.1 p.2 hu
  have hv : Tendsto (fun i => (X i 0,P i 0)) atTop (𝓝 (Y 0,Q 0)) := by
    rw [hy,hq]
    exact ha
  refine ⟨Y,Q,hs,hk 0,?_⟩
  intro t ht'
  have hlim := path_limit h hm hf hx hs he (hk 0) hv t
  have hy₁ : Tendsto (fun i => X i t) atTop (𝓝 (Y t)) := continuous_fst.continuousAt.tendsto.comp hlim
  exact le_of_tendsto hy₁.norm (ht t ht')

#print axioms convergesC1.restrict
#print axioms convergesC1.evaluate
#print axioms energy_limit
#print axioms path_limit
#print axioms trapped_limit
end Helmholtz.Concentration.Virial
end
