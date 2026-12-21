import CnEnergy

/-!
Appendix A, lines 2699 and 2720–2724. A countable product of compact balls gives a single subsequence on all rational times, and the common speed bound extends it to real times.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

def UniformTime {D : Type*} [NormedAddCommGroup D] (F : ℕ → ℝ → D) (f : ℝ → D) :=
  ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ R → ‖F n t-f t‖ ≤ ε

def Speed {D : Type*} [NormedAddCommGroup D] (f : ℝ → D) (B : ℝ) :=
  ∀ s t : ℝ, ‖f s - f t‖ ≤ B*|s-t|

variable {D : Type*} [NormedAddCommGroup D] {F : ℕ → ℝ → D}
variable {B : ℝ} {f : ℝ → D}

theorem triangle_norm (x y z : D) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

#print axioms triangle_norm

theorem UniformTime.evaluate (h : UniformTime F f) (t : ℝ) :
    Tendsto (fun n ↦ F n t) atTop (𝓝 (f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h |t| (abs_nonneg _) (ε/2) (by positivity)] with n hn
  rw [dist_eq_norm]
  exact (hn t le_rfl).trans_lt (half_lt_self hε)

theorem UniformTime.restrict (h : UniformTime F f) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    UniformTime (fun i ↦ F (σ i)) f :=
  fun R hR ε hε ↦ hs.tendsto_atTop.eventually (h R hR ε hε)

theorem Speed.cont (h : Speed f B) (hb : 0 < B) : Continuous f := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε/B,by positivity,?_⟩
  intro y hy
  rw [Real.dist_eq] at hy
  rw [dist_eq_norm]
  exact (h y x).trans_lt ((lt_div_iff₀' hb).mp hy)

theorem speed_limit (hu : ∀ n, Speed (F n) B)
    (h : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t))) : Speed f B := by
  intro s t
  exact le_of_tendsto ((h s).sub (h t)).norm (Eventually.of_forall fun n ↦ hu n s t)

theorem rational_times [ProperSpace D] (hu : ∀ n, Speed (F n) B)
    (hz : ∀ n, ‖F n 0‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ q : ℚ, CauchySeq (fun n ↦ F (σ n) (q:ℝ)) := by
  let K := fun q : ℚ ↦ Metric.closedBall (0:D) (B*|(q:ℝ)|+B)
  let Z := fun n (q : ℚ) ↦ F n (q:ℝ)
  have hc : IsCompact (Set.pi univ K) := isCompact_univ_pi fun q ↦ isCompact_closedBall _ _
  have hZ : ∀ n, Z n ∈ Set.pi univ K := by
    intro n q _
    change F n (q:ℝ) ∈ Metric.closedBall (0:D) _
    rw [Metric.mem_closedBall,dist_zero_right]
    have he := hu n (q:ℝ) 0
    rw [sub_zero] at he
    have hh := triangle_norm (F n (q:ℝ)) (F n 0) 0
    rw [sub_zero,sub_zero] at hh
    exact hh.trans (add_le_add he (hz n))
  obtain ⟨z,_,σ,hs,h⟩ := hc.tendsto_subseq hZ
  exact ⟨σ,hs,fun q ↦ (tendsto_pi_nhds.mp h q).cauchySeq⟩

theorem extend_rational (hb : 0 < B) (hu : ∀ n, Speed (F n) B)
    (hr : ∀ q : ℚ, CauchySeq (fun n ↦ F n (q:ℝ))) (s : ℝ) :
    CauchySeq (fun n ↦ F n s) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (show s < s+ε/4/B from lt_add_of_pos_right _ (by positivity))
  have h₁ : B*|s-(q:ℝ)| < ε/4 := by
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hq)]
    exact (lt_div_iff₀' hb).mp (by linarith)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hr q) (ε/4) (by positivity)
  refine ⟨N,?_⟩
  intro n hn m hm
  have h₂ := hN n hn m hm
  rw [dist_eq_norm] at h₂ ⊢
  have h₃ := hu m (q:ℝ) s
  rw [abs_sub_comm] at h₃
  apply (triangle_norm (F n s) (F n q) (F m s)).trans_lt
  exact (add_le_add (hu n s q) ((triangle_norm (F n q) (F m q) (F m s)).trans
    (add_le_add h₂.le h₃))).trans_lt (by linarith)

theorem speed_subsequence [ProperSpace D] (hb : 0 < B) (hu : ∀ n, Speed (F n) B)
    (hz : ∀ n, ‖F n 0‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (f : ℝ → D), StrictMono σ ∧ Speed f B ∧
      ∀ t, Tendsto (fun n ↦ F (σ n) t) atTop (𝓝 (f t)) := by
  obtain ⟨σ,hs,hr⟩ := rational_times hu hz
  have hv := fun n ↦ hu (σ n)
  choose f hf using fun s ↦ cauchySeq_tendsto_of_complete (extend_rational hb hv hr s)
  exact ⟨σ,f,hs,speed_limit hv hf,hf⟩

#print axioms UniformTime.evaluate
#print axioms UniformTime.restrict
#print axioms Speed.cont
#print axioms speed_limit
#print axioms rational_times
#print axioms extend_rational
#print axioms speed_subsequence

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
