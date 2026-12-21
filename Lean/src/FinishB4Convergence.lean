import FinishB4Media

/-! §5, lines 1442–1444. Uniform convergence of the compressed
approximants through the fourth derivative, with an explicit modulus.
At a point exterior to the unit circle use equality of the full jets.
The interior bound also covers points on the unit circle. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.P1S5Prior
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2500000

variable {w f : Plane → ℝ} {M r β ε : ℝ} {l j : ℕ} {n m : Medium}

def LipFour (n : Medium) (M : ℝ) :=
  ∀ j : ℕ, j ≤ 4 → ∀ x y,
    ‖iteratedFDeriv ℝ j n.n x - iteratedFDeriv ℝ j n.n y‖ ≤ M*‖x-y‖

def error (l : ℕ) (ε M r : ℝ) := M * (2*r) + (1-factor l r)*ε

theorem error_zero (l : ℕ) (ε M : ℝ) :
    Tendsto (error l ε M) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (error l ε M) 0 := by
    unfold error factor
    fun_prop (disch := norm_num)
  have h := hc.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  simpa [error,factor] using h

theorem error_nonneg (l : ℕ) (he : 0 ≤ ε) (hM : 0 ≤ M) (hr : 0 < r) :
    0 ≤ error l ε M r :=
  add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (factor_le_one l hr)) he)

theorem factor_le_cost (l j : ℕ) (hr : 0 < r) : factor l r ≤ cost l j r := by
  have hf : 0 < factor l r := by unfold factor; positivity
  exact le_mul_of_one_le_right hf.le (one_le_pow₀ (by linarith : 1 ≤ 1+r))

theorem Kernel.local_error (h : Kernel w r) (hf : ContDiff ℝ j f) (hj : j ≤ l)
    (hM : 0 ≤ M) (hb : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ ε)
    (hl : ∀ x y, ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j f y‖ ≤ M * ‖x-y‖)
    {x : Plane} (hx : ‖x‖ ≤ 1) :
    ‖iteratedFDeriv ℝ j (scale w f l r) x - iteratedFDeriv ℝ j f x‖ ≤ error l ε M r := by
  let a := convolve w (iteratedFDeriv ℝ j f) ((1+r) • x)
  let b := iteratedFDeriv ℝ j f x
  let c := cost l j r
  have hc : 0 ≤ c := (cost_pos _ _ h.pos).le
  have hc' : c ≤ 1 := cost_le_one h.pos (by omega)
  have hd : factor l r ≤ c := factor_le_cost _ _ h.pos
  have ha : ‖a - b‖ ≤ M * (2*r) :=
    convolution_error h.large (hf.continuous_iteratedFDeriv le_rfl) hM hl hx
  rw [h.scale_jet hf]
  change ‖c • a - b‖ ≤ _
  have ht := norm_sub_le_norm_sub_add_norm_sub (c • a) (c • b) b
  apply ht.trans
  rw [← smul_sub,show c • b - b = (c-1) • b by rw [sub_smul,one_smul],
    norm_smul,norm_smul,Real.norm_of_nonneg hc,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hc'),neg_sub]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hc').trans ha)
    (mul_le_mul (sub_le_sub_left hd 1) (hb x) (norm_nonneg _)
      (sub_nonneg.mpr (hd.trans hc')))

theorem contrast_lip (h : ContDiff ℝ j f) (x y : Plane) :
    iteratedFDeriv ℝ j (fun z => f z-1) x - iteratedFDeriv ℝ j (fun z => f z-1) y =
      iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j f y := by
  by_cases hj : j = 0
  · subst j
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
      sub_sub_sub_cancel_right]
  rw [contrast h hj]

theorem contrast_pair {g : Plane → ℝ} (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g)
    (x : Plane) :
    iteratedFDeriv ℝ j (fun z => f z-1) x - iteratedFDeriv ℝ j (fun z => g z-1) x =
      iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g x := by
  change iteratedFDeriv ℝ j (f - fun _ => 1) x - iteratedFDeriv ℝ j (g - fun _ => 1) x = _
  rw [iteratedFDeriv_sub hf contDiff_const,iteratedFDeriv_sub hg contDiff_const,
    Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]

theorem Kernel.error_bound (h : Kernel w r) (hl : 4 ≤ l) (hM : 0 ≤ M)
    (hn : n ∈ Helmholtz.Simple.Diff.regular l β ε) (hu : LipFour n M) (hm : m.n = adjusted w n l r) :
    ∀ j : ℕ, j ≤ 4 → ∀ x,
      ‖iteratedFDeriv ℝ j m.n x - iteratedFDeriv ℝ j n.n x‖ ≤ error l ε M r := by
  intro j hj x
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · have h1 : ContDiff ℝ j n.n := (native hn).of_le (by exact_mod_cast hj.trans hl)
    have h2 : ContDiff ℝ j m.n := by
      rw [hm]
      exact contDiff_infty.mp (h.smooth_adjusted n l) j
    rw [← contrast_pair h2 h1,hm,adjusted_sub]
    refine h.local_error (hn.1.of_le (by exact_mod_cast hj.trans hl)) (hj.trans hl)
      hM (HourD.regular_jets hn j (hj.trans hl)) ?_ hx
    intro y z
    rw [contrast_lip h1]
    exact hu j hj y z
  · have he : iteratedFDeriv ℝ j m.n x = iteratedFDeriv ℝ j n.n x :=
      congrFun (exterior_jet m n x hx) (⟨j,by omega⟩ : Fin 5)
    rw [he,sub_self,norm_zero]
    exact error_nonneg l ((norm_nonneg _).trans (regular_pointwise hn x)) hM h.pos

theorem exists_scale {δ : ℝ} (hl : 4 ≤ l) (hM : 0 ≤ M)
    (hn : n ∈ Helmholtz.Simple.Diff.regular l β ε) (hu : LipFour n M) (hd : 0 < δ) :
    ∃ r w, Kernel w r ∧ ∃ m : Medium, m.n = adjusted w n l r ∧
      ContDiff ℝ ∞ m.n ∧ Close 4 δ m.n n.n := by
  obtain ⟨r,hr,he⟩ := (eventually_mem_nhdsWithin.and
    ((error_zero l ε M).eventually (gt_mem_nhds hd))).exists
  obtain ⟨w,hw⟩ := kernel_exists (show 0 < r from hr)
  obtain ⟨m,hm⟩ := hw.medium n l
  exact ⟨r,w,hw,m,hm,by rw [hm]; exact hw.smooth_adjusted n l,
    fun j hj x => (hw.error_bound hl hM hn hu hm j hj x).trans_lt he⟩

#print axioms exists_scale
end Helmholtz.Simple.Diff.Smoothing
end
