import Helmholtz.P1S4Ascoli

/-! Lemma 4.2, line 845, C. The C¹ subsequence is derived from
Smoothing. Uniform convergence of the gradient on each compact set
identifies the second component of the limit with its derivative. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.Data
open scoped Topology
namespace Helmholtz.P1S4Compact

abbrev Space := ℝ × (Plane →L[ℝ] ℝ)
def jet (f : Plane → ℝ) (x : Plane) : Space := (f x,fderiv ℝ f x)

theorem identify {F : ℕ → Plane → ℝ} (hd : ∀ n, Differentiable ℝ (F n))
    {g : Plane → Space} (hg : Continuous g)
    (ht : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (fun n => jet (F n)) g atTop K) :
    let a := fun x => (g x).1
    ContDiff ℝ 1 a ∧ (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (a x))) ∧
      (∀ K : Set Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ x ∈ K, |F n x-a x| + ‖fderiv ℝ (F n) x-fderiv ℝ a x‖ < ε) := by
  intro a
  have hp (x : Plane) : Tendsto (fun n => F n x) atTop (𝓝 (a x)) :=
    (continuous_fst.tendsto (g x)).comp
      ((ht _ (isCompact_singleton (x:=x))).tendsto_at (mem_singleton x))
  have hj (x : Plane) : HasFDerivAt a (g x).2 x := by
    have hu : TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (fun y => (g y).2) atTop
        (Metric.ball x 1) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht _ (isCompact_closedBall x 1))
        ε he] with n hn
      intro y hy
      have h := hn y (Metric.ball_subset_closedBall hy)
      rw [Prod.dist_eq] at h
      exact (max_lt_iff.mp h).2
    exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hu
      (fun n y _ => (hd n y).hasFDerivAt) (fun y _ => hp y) (Metric.mem_ball_self one_pos)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hj x).differentiableAt,?_⟩,hp,?_⟩
  · rw [show fderiv ℝ a = fun x => (g x).2 from funext fun x => (hj x).fderiv]
    exact hg.snd
  intro K hK ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht K hK) (ε/2) (by positivity)] with n hn
  intro x hx
  have h := hn x hx
  rw [dist_comm,Prod.dist_eq,max_lt_iff,Real.dist_eq,dist_eq_norm] at h
  rw [(hj x).fderiv]
  exact (add_lt_add h.1 h.2).trans_eq (by ring)

theorem extract {F : ℕ → Plane → ℝ} {c D B H : ℝ} (hc : 0 < c)
    (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hd : ∀ n, Differentiable ℝ (F n))
    (hbd : ∀ n x, c ≤ F n x ∧ F n x ≤ D)
    (hder : ∀ n x, ‖fderiv ℝ (F n) x‖ ≤ B)
    (hmod : ∀ n x y, ‖fderiv ℝ (F n) x - fderiv ℝ (F n) y‖ ≤ H*‖x-y‖^(1/4:ℝ)) :
    ∃ (φ : ℕ → ℕ) (a : Plane → ℝ), StrictMono φ ∧ ContDiff ℝ 1 a ∧
      (∀ x, c ≤ a x ∧ a x ≤ D) ∧
      (∀ K : Set Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ x ∈ K, |F (φ n) x-a x| + ‖fderiv ℝ (F (φ n)) x-fderiv ℝ a x‖ < ε) := by
  let w := fun r : ℝ => B*r + H*r^(1/4:ℝ)
  have hw : Tendsto w (𝓝 0) (𝓝 0) := by
    have hw' : Continuous w := by unfold w; fun_prop (disch := positivity)
    simpa [w,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using (hw'.continuousAt (x:=0)).tendsto
  have hjet (n x) : ‖jet (F n) x‖ ≤ max D B := by
    rw [Prod.norm_def]
    change max ‖F n x‖ ‖fderiv ℝ (F n) x‖ ≤ _
    rw [Real.norm_of_nonneg (hc.le.trans (hbd n x).1)]
    exact max_le_max (hbd n x).2 (hder n x)
  have hcont (n x y) : dist (jet (F n) x) (jet (F n) y) ≤ w (dist x y) := by
    have h := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd n x) (fun x _ => hder n x) (mem_univ y) (mem_univ x)
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,dist_eq_norm]
    exact max_le (h.trans (le_add_of_nonneg_right (by positivity)))
      ((hmod n x y).trans (le_add_of_nonneg_left (by positivity)))
  obtain ⟨g,hg,φ,hφ,ht⟩ := P1S4Ascoli.family (fun n => jet (F n)) _ w hw hjet hcont
  obtain ⟨ha,hp,hlim⟩ := identify (F:=F ∘ φ) (fun n => hd (φ n)) hg ht
  refine ⟨φ,fun x => (g x).1,hφ,ha,?_,hlim⟩
  intro x
  exact isClosed_Icc.mem_of_tendsto (hp x) (Eventually.of_forall fun n => hbd (φ n) x)

theorem sequence (m : ℝ → Plane → ℝ) (hs : Smoothing m)
    (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝[>] 0)) :
    ∃ (ψ : ℕ → ℕ) (a : Plane → ℝ) (c D : ℝ), StrictMono ψ ∧ ContDiff ℝ 1 a ∧
      0 < c ∧ (∀ x, c ≤ a x ∧ a x ≤ D) ∧
      (∀ K : Set Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ x ∈ K, |m (σ (ψ n)) x-a x| + ‖fderiv ℝ (m (σ (ψ n))) x-fderiv ℝ a x‖ < ε) := by
  obtain ⟨⟨c,D,hc,_,hbd⟩,hmod,hder⟩ := hs
  obtain ⟨H,hh,hH⟩ := hmod (1/4) (by norm_num) (by norm_num)
  obtain ⟨B,hb,hB⟩ := hder 1 le_rfl
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hσ.eventually (hbd.and (hH.and hB)))
  let F := fun n => m (σ (j+n))
  have hF (n : ℕ) := hj (j+n) (Nat.le_add_right j n)
  have he (n : ℕ) (x : Plane) : ‖fderiv ℝ (F n) x‖ ≤ B := by
    simpa [F] using (hF n).2.2 x
  obtain ⟨φ,a,hφ,ha,hbounds,hlim⟩ := extract (F:=F) hc hb.le hh.le
    (D:=D) (fun n => (hF n).1.1.differentiable (by simp))
    (fun n => (hF n).1.2) he (fun n => (hF n).2.1)
  exact ⟨fun n => j+φ n,a,c,D,fun _ _ h => Nat.add_lt_add_left (hφ h) j,
    ha,hc,hbounds,hlim⟩

#print axioms sequence
#print axioms identify
#print axioms extract
end Helmholtz.P1S4Compact
end
