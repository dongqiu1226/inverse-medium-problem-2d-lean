import Helmholtz.P1Transfer

/-! Lemma 4.2, lines 845–891, C. Sample true trajectories of a
perturbed vector field in the same signed mesh as the box centers.
Compactness and limit uniqueness give a uniform finite-time estimate
with no Lipschitz constant for the reference vector field. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.P1Polygon
open scoped Topology
namespace Helmholtz.P1S4Approx

variable {K : Set Pair} {X Y : Pair → Pair} {B d T : ℝ}
  {ω : ℝ → ℝ} {u : ℝ → Pair}

theorem chord (hw : Monotone ω) (hz : ω 0 = 0)
    (hb : 0 ≤ B) (hd : 0 < d) (h1 : d ≤ 1)
    (hY : ∀ x ∈ K, ‖Y x‖ ≤ B)
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Y x-Y y‖ ≤ ω ‖x-y‖)
    (hX : ∀ x ∈ K, ‖X x - Y x‖ ≤ d)
    (hu : ∀ s, HasDerivAt u (X (u s)) s)
    (hk : ∀ s, |s| ≤ T → u s ∈ K)
    {x y : ℝ} (hx : |x| ≤ T) (hy : |y| ≤ T) (he : |y-x| ≤ d) :
    ‖u y - u x - (y-x) • Y (u x)‖ ≤ (B+1)*(d^2+d*ω ((B+1)*d)) := by
  have hi (s : ℝ) (hs : s ∈ uIcc x y) : |s| ≤ T :=
    abs_le.mpr (uIcc_subset_Icc (abs_le.mp hx) (abs_le.mp hy) hs)
  have hv (s : ℝ) (hs : s ∈ uIcc x y) : ‖X (u s)‖ ≤ B+1 := by
    have h := hk s (hi s hs)
    exact (norm_le_norm_sub_add _ (Y (u s))).trans
      ((add_le_add ((hX _ h).trans h1) (hY _ h)).trans_eq (add_comm _ _))
  have hspeed (s : ℝ) (hs : s ∈ uIcc x y) : ‖u s-u x‖ ≤ (B+1)*d := by
    have hmvt := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun l _ => (hu l).hasDerivWithinAt) hv left_mem_uIcc hs
    have hf : ‖s-x‖ ≤ d := by
      rw [← dist_eq_norm,dist_comm]
      refine (Real.dist_left_le_of_mem_uIcc hs).trans ?_
      rw [dist_comm,Real.dist_eq]
      exact he
    exact hmvt.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  let f := fun s => u s - s • Y (u x)
  have der (s : ℝ) : HasDerivAt f (X (u s)-Y (u x)) s := by
    simpa only [f,id_eq,one_smul] using! (hu s).sub ((hasDerivAt_id s).smul_const (Y (u x)))
  have hder (s : ℝ) (hs : s ∈ uIcc x y) :
      ‖X (u s) - Y (u x)‖ ≤ d + ω ((B+1)*d) := by
    have h := hk s (hi s hs)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Y (u s)) _).trans
      (add_le_add (hX _ h) ((hm _ h _ (hk x hx)).trans (hw (hspeed s hs))))
  have hc := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun l _ => (der l).hasDerivWithinAt) hder left_mem_uIcc right_mem_uIcc
  have hp : 0 ≤ ω ((B+1)*d) := hz.ge.trans (hw (by positivity))
  rw [show u y-u x-(y-x) • Y (u x) = f y-f x by unfold f; rw [sub_smul]; abel]
  rw [Real.norm_eq_abs] at hc
  refine (hc.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_
  rw [show (d + ω ((B+1)*d))*d = d^2 + d*ω ((B+1)*d) by ring]
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hb)

theorem sampled (hw : Monotone ω) (hz : ω 0 = 0)
    (hb : 0 ≤ B) (hd : 0 < d) (h1 : d ≤ 1)
    (hY : ∀ x ∈ K, ‖Y x‖ ≤ B)
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Y x-Y y‖ ≤ ω ‖x-y‖)
    (hX : ∀ x ∈ K, ‖X x - Y x‖ ≤ d)
    (hu : ∀ s, HasDerivAt u (X (u s)) s)
    (hk : ∀ s, |s| ≤ T → u s ∈ K) {t : ℝ} (ht : |t| ≤ T) :
    ∃ w : ℕ → Pair, w 0 = u 0 ∧ w (mesh t d) = u t ∧
      (∀ k ≤ mesh t d, w k ∈ K) ∧
      (∀ k < mesh t d, ‖w (k+1) - w k - (t/(mesh t d:ℝ)) • Y (w k)‖ ≤
        (B+1)*(d^2+d*ω ((B+1)*d))) := by
  obtain ⟨hl,hlo,_⟩ := mesh_bounds ht hd h1
  let L := mesh t d
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  let s := fun k : ℕ => (k:ℝ)*(t/(L:ℝ))
  have hs : |t/(L:ℝ)| ≤ d := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact hlo
  have htime (k : ℕ) (h : k ≤ L) : |s k| ≤ T := by
    unfold s
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (abs_nonneg _)).trans ?_
    rw [abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
    exact ht
  refine ⟨fun k => u (s k),by simp [s],?_,fun k h => hk _ (htime k h),?_⟩
  · change u ((L:ℝ)*(t/(L:ℝ))) = _
    rw [mul_div_cancel₀ _ hp.ne']
  · intro k h
    have ds : s (k+1) - s k = t/(L:ℝ) := by simp [s,add_mul]
    have he := chord hw hz hb hd h1 hY hm hX hu hk (htime k h.le) (htime (k+1) h)
      (by rwa [ds])
    rw [ds] at he
    exact he

theorem dependence
    (m : ℝ → Data.Plane → ℝ) (hu : LimitUniqueness m)
    (σ : ℕ → ℝ) (a : Data.Plane → ℝ)
    (hσ : Tendsto σ atTop (𝓝[>] 0)) (ha : ContDiff ℝ 1 a) (hp : ∀ x, 0 < a x)
    (hc : ∀ K : Set Data.Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ K, |m (σ j) x - a x| + ‖fderiv ℝ (m (σ j)) x - fderiv ℝ a x‖ < ε)
    (Φ : ℝ → Pair → Pair) (hΦ : Continuous (Function.uncurry Φ))
    (hf : ∀ z, Trajectory a z (fun t => Φ t z))
    (hy : Continuous (Hamilton a))
    {ω : ℝ → ℝ} (hw : Monotone ω) (ho : ContinuousAt ω 0) (hz : ω 0 = 0)
    {K : Set Pair} (hk : IsCompact K) {T B r ε : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hr : 0 < r) (_he : 0 < ε)
    (hb : ∀ x ∈ K, ‖Hamilton a x‖ ≤ B)
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Hamilton a x-Hamilton a y‖ ≤ ω ‖x-y‖) :

    ∃ δ : ℝ, 0 < δ ∧ ∀ Y' : Pair → Pair, (∀ x ∈ K, ‖Y' x - Hamilton a x‖ ≤ δ) →
      ∀ u : ℝ → Pair, (∀ s, HasDerivAt u (Y' (u s)) s) →
      (∀ s, |s| ≤ T → u s ∈ K) → r ≤ ‖(u 0).2‖ →
      ∀ t, |t| ≤ T → dist (u t) (Φ t (u 0)) ≤ ε/2 := by
  have hsep : ∀ (t : ℝ) (u : ℝ → Pair), |t| ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, u s ∈ K) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (t • Hamilton a (u s)) (Icc 0 1) s) →
      (t,u 0,u 1) ∉ P1Transfer.separated Φ r ε := by
    intro t u _ _ hd hbad
    have hpos : 0 < ‖(u 0).2‖ := hr.trans_le hbad.1
    have huniq := hu σ a hσ ha hp hc (u 0)
      (div_pos (pow_pos hpos 2) (hp _))
    have heq := P1Segment.endpoint (Hamilton a) Φ (fun z => (hf z).1)
      (fun z => (hf z).2) u t hd
      (fun w hw hder s => congrFun (huniq.unique (show Trajectory a (u 0) w from
        ⟨hw,hder⟩) (hf (u 0))) s)
    have hdist : ε/2 ≤ dist (Φ t (u 0)) (u 1) := hbad.2
    rw [heq,dist_self] at hdist
    linarith
  have H := exclude hy hw ho hz hk hT hB (by positivity : 0 ≤ B+1) hb hm
    (P1Transfer.closed hΦ r ε) hsep
  have H' : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d < 1 := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with d hd h1
    exact ⟨hd,h1⟩
  obtain ⟨d,hgap,hd,h1⟩ := (H.and H').exists
  refine ⟨d,hd,?_⟩
  intro Y' hY u hu hK h0 t ht
  obtain ⟨w,hstart,hend,hinside,hstep⟩ := sampled hw hz hB hd (le_of_lt h1) hb hm hY hu hK ht
  have hbad := hgap t ht w hinside hstep
  rw [hstart,hend] at hbad
  rw [dist_comm]
  exact le_of_not_gt fun ht' => hbad ⟨h0,ht'.le⟩

#print axioms dependence
#print axioms chord
#print axioms sampled
end Helmholtz.P1S4Approx
end
