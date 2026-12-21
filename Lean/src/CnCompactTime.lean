import CnAscoli

/-!
Appendix A, line 2699. Upgrade pointwise convergence to convergence on every bounded interval. A time interval is covered by finitely many neighborhoods, all with the same radius fixed by the speed bound.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

variable {D : Type*} [NormedAddCommGroup D] {B : ℝ} {F : ℕ → ℝ → D} {f : ℝ → D}

theorem finite_times (h : ∀ t, Tendsto (fun i ↦ F i t) atTop (𝓝 (f t)))
    (K : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ K, ‖F i t-f t‖ ≤ ε := by
  classical
  induction K using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun i t ht ↦ by simp at ht)
  | @insert t K _ ih =>
    filter_upwards [ih,Metric.tendsto_nhds.mp (h t) ε hε] with i hi ht
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl|hk
    · rw [dist_eq_norm] at ht
      exact ht.le
    · exact hi s hk

theorem uniform_time (hb : 0 < B) (hu : ∀ n, Speed (F n) B)
    (h : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t))) : UniformTime F f := by
  intro R _ ε hε
  let δ := (ε/3)/B
  have hδ : 0 < δ := by unfold δ; positivity
  let U := fun s : ℝ ↦ Metric.ball s δ
  have hcov : Icc (-R) R ⊆ ⋃ t, U t :=
    fun t _ ↦ Set.mem_iUnion.mpr ⟨t,Metric.mem_ball_self hδ⟩
  obtain ⟨K,hK⟩ := isCompact_Icc.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) hcov
  filter_upwards [finite_times h K (show 0 < ε/3 by positivity)] with n hn
  intro t ht
  obtain ⟨s,hs,hu'⟩ := Set.mem_iUnion₂.mp (hK (abs_le.mp ht))
  have hd : |t-s| < (ε/3)/B := by
    simpa only [U,Metric.mem_ball,Real.dist_eq] using hu'
  have hp := (lt_div_iff₀' hb).mp hd
  have hf := speed_limit hu h s t
  rw [abs_sub_comm] at hf
  apply (triangle_norm (F n t) (F n s) (f t)).trans
  apply (add_le_add (hu n t s) ((triangle_norm (F n s) (f s) (f t)).trans
    (add_le_add (hn s hs) hf))).trans
  linarith

theorem ascoli [ProperSpace D] (hb : 0 < B) (hu : ∀ n, Speed (F n) B)
    (hz : ∀ n, ‖F n 0‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (f : ℝ → D), StrictMono σ ∧ Continuous f ∧
      UniformTime (fun i ↦ F (σ i)) f := by
  obtain ⟨σ,f,hs,hf,he⟩ := speed_subsequence hb hu hz
  exact ⟨σ,f,hs,hf.cont hb,uniform_time hb (fun n ↦ hu (σ n)) he⟩

theorem UniformTime.together (h : UniformTime F f) (hc : Continuous f)
    {t : ℕ → ℝ} {s : ℝ} (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun i ↦ F i (t i)) atTop (𝓝 (f s)) := by
  have hg : ∀ᶠ i in atTop, |t i| < |s|+1 := ht.abs.eventually (Iio_mem_nhds (by linarith))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  filter_upwards [hg,h (|s|+1) (by positivity) _ hp,
    Metric.tendsto_nhds.mp ((hc.tendsto s).comp ht) _ hp] with i hi hu he
  apply (dist_triangle _ (f (t i)) _).trans_lt
  rw [dist_eq_norm (F i (t i))]
  exact (add_lt_add_of_le_of_lt (hu _ hi.le) he).trans_eq (add_halves ε)

theorem time_stability {G : ℕ → ℝ → D} (h : UniformTime F f)
    (hG : ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ R → ‖G n t-F n t‖ ≤ ε) : UniformTime G f := by
  intro R hR ε hε
  have hp : 0 < ε/2 := by positivity
  filter_upwards [h R hR _ hp,hG R hR _ hp] with i hi hj
  intro t ht
  exact (triangle_norm (G i t) (F i t) (f t)).trans
    ((add_le_add (hj t ht) (hi t ht)).trans_eq (add_halves ε))

#print axioms finite_times
#print axioms uniform_time
#print axioms ascoli
#print axioms UniformTime.together
#print axioms time_stability

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
