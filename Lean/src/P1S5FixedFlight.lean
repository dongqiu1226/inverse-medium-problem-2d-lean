import Mathlib

/-!
Class A/C. Lemma 5.5, source/main.tex 1629–1642, 1665–1672.
A limit of bounded trajectories at any fixed time. Only the limit
vector field requires a Lipschitz bound.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Set Filter Metric
open scoped Topology NNReal
set_option maxHeartbeats 1100000

theorem gronwall_small (K T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ gronwallBound δ K δ T < ε := by
  have hc : Continuous (fun δ => gronwallBound δ K δ T) := by
    by_cases h : K = 0
    · simp only [gronwallBound,if_pos h]
      fun_prop
    simp only [gronwallBound,if_neg h]
    fun_prop
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), gronwallBound δ K δ T < ε :=
    (hc.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).eventually
      (gt_mem_nhds (by simpa only [gronwallBound_ε0_δ0] using hε))
  exact (eventually_mem_nhdsWithin.and he).exists

theorem fixed_flight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → E → E} {G : E → E} {x : ℕ → ℝ → E} {y : ℝ → E}
    {K : ℝ≥0} {T : ℝ} {A : Set E} (hT : 0 ≤ T)
    (hf : TendstoUniformlyOn F G atTop A) (hg : LipschitzOnWith K G A)
    (hx : ∀ i t, HasDerivAt (x i) (F i (x i t)) t)
    (hy : ∀ t, HasDerivAt y (G (y t)) t)
    (hA : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 T, x i t ∈ A) (hB : ∀ t ∈ Icc 0 T, y t ∈ A)
    (h₀ : Tendsto (fun i => x i 0) atTop (𝓝 (y 0))) :
    Tendsto (fun i => x i T) atTop (𝓝 (y T)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hε'⟩ := gronwall_small K T hε
  filter_upwards [hA,Metric.tendsto_nhds.mp h₀ δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hf δ hδ] with i hi hinit hcl
  have hx' : Continuous (x i) := continuous_iff_continuousAt.mpr fun t => (hx i t).continuousAt
  have hy' : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have h := dist_le_of_approx_trajectories_ODE_of_mem (s:=fun _ => A)
    (v:=fun _ => G) (f':=fun t => F i (x i t)) (g':=fun t => G (y t))
    (a:=0) (b:=T) (εf:=δ) (εg:=0) (fun _ _ => hg)
    hx'.continuousOn (fun t _ => (hx i t).hasDerivWithinAt)
    (fun t ht => by rw [dist_comm]; exact (hcl _ (hi t (Ico_subset_Icc_self ht))).le)
    (fun t ht => hi t (Ico_subset_Icc_self ht))
    hy'.continuousOn (fun t _ => (hy t).hasDerivWithinAt) (fun _ _ => le_of_eq (dist_self _))
    (fun t ht => hB t (Ico_subset_Icc_self ht)) hinit.le T ⟨hT,le_rfl⟩
  rw [add_zero,sub_zero] at h
  exact h.trans_lt hε'

#print axioms gronwall_small
#print axioms fixed_flight
end Helmholtz.Interfaces.RayForms
end
