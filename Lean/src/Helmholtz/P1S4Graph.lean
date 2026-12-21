import Helmholtz.P1S4Jet
import Helmholtz.P1Transfer

/-! Lemma 4.2, lines 845–891, C. Compactness of the graph of the
endpoint map. A continuous vector field, unique global trajectories
and local compact containment imply joint continuity of the flow. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.P1Mesh
open scoped Topology
namespace Helmholtz.P1S4Graph

def modulus (T B : ℝ) (ω : ℝ → ℝ) (r : ℝ) := T * ω (T*B*r)

theorem control {K : Set Pair} {Y : Pair → Pair} {B t T : ℝ}
    {ω : ℝ → ℝ} {u : ℝ → Pair}
    (hw : Monotone ω) (hB : 0 ≤ B) (ht : |t| ≤ T)
    (hY : ∀ x ∈ K, ‖Y x‖ ≤ B)
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Y x-Y y‖ ≤ ω ‖x-y‖)
    (hu : ∀ s, HasDerivAt u (t • Y (u s)) s)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, u s ∈ K) :
    (t,u) ∈ controls Y (modulus T B ω) 0 := by
  intro s hs r hr
  have hT := (abs_nonneg _).trans ht
  have hv (a) (ha : a ∈ Icc (0:ℝ) 1) : ‖t • Y (u a)‖ ≤ T*B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ht (hY _ (hk _ ha)) (norm_nonneg _) hT
  have hspeed (a) (ha : a ∈ uIcc s r) : ‖u a-u s‖ ≤ T*B*‖r-s‖ := by
    have H := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun l _ => (hu l).hasDerivWithinAt) hv hs (uIcc_subset_Icc hs hr ha)
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← dist_eq_norm,dist_comm,← dist_eq_norm,dist_comm r]
    exact Real.dist_left_le_of_mem_uIcc ha
  let f := fun a => u a - a • (t • Y (u s))
  have der (a : ℝ) : HasDerivAt f (t • Y (u a)-t • Y (u s)) a := by
    simpa only [f,id_eq,one_smul] using! (hu a).sub ((hasDerivAt_id a).smul_const (t • Y (u s)))
  have hder (a) (ha : a ∈ uIcc s r) :
      ‖t • Y (u a) - t • Y (u s)‖ ≤ modulus T B ω ‖r-s‖ := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ht ((hm _ (hk _ (uIcc_subset_Icc hs hr ha)) _ (hk _ hs)).trans
      (hw (hspeed a ha))) (norm_nonneg _) hT
  have H := (convex_uIcc s r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun l _ => (der l).hasDerivWithinAt) hder left_mem_uIcc right_mem_uIcc
  dsimp only
  rw [add_zero,show u r-u s-(r-s) • (t • Y (u s)) = f r-f s by unfold f; rw [sub_smul]; abel]
  exact H

theorem trial {K : Set Pair} {Y : Pair → Pair} {B t T : ℝ}
    {ω : ℝ → ℝ} {u : ℝ → Pair}
    (hw : Monotone ω) (hB : 0 ≤ B) (ht : |t| ≤ T)
    (hY : ∀ x ∈ K, ‖Y x‖ ≤ B)
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Y x-Y y‖ ≤ ω ‖x-y‖)
    (hu : ∀ s, HasDerivAt u (Y (u s)) s)
    (hk : ∀ s, |s| ≤ T → u s ∈ K) :
    ∃ w : ℝ → Pair, w 0 = u 0 ∧ w 1 = u t ∧ (∀ s, w s ∈ K) ∧
      (t,w) ∈ controls Y (modulus T B ω) 0 := by
  let v := fun s => u (t*s)
  have hv (s : ℝ) : HasDerivAt v (t • Y (v s)) s := by
    simpa only [Function.comp_def,mul_one,id_eq,v] using!
      (hu (t*s)).scomp s ((hasDerivAt_id' s).const_mul t)
  have hvK (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : v s ∈ K := by
    apply hk
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans ht
  let w := fun s => if s ∈ Icc (0:ℝ) 1 then v s else u 0
  refine ⟨w,by simp [w,v],by simp [w,v],?_,?_⟩
  · intro s
    unfold w
    split
    · exact hvK s ‹_›
    · exact hk _ (by simpa using (abs_nonneg _).trans ht)
  · intro s hs r hr
    simpa only [w,if_pos hs,if_pos hr] using
      control hw hB ht hY hm hv hvK s hs r hr

theorem continuous {Y : Pair → Pair} (hy : Continuous Y)
    (Φ : ℝ → Pair → Pair) (h0 : ∀ z, Φ 0 z = z)
    (hf : ∀ z s, HasDerivAt (fun τ => Φ τ z) (Y (Φ s z)) s)
    (huniq : ∀ z (u : ℝ → Pair), u 0 = z → (∀ s, HasDerivAt u (Y (u s)) s) → ∀ s, u s = Φ s z)
    (hk : ∀ p : ℝ × Pair, ∀ T : ℝ, 0 < T → ∃ K : Set Pair, IsCompact K ∧
      ∀ᶠ q : ℝ × Pair in 𝓝 p, ∀ s, |s| ≤ T → Φ s q.2 ∈ K) :
    Continuous (Function.uncurry Φ) := by
  rw [continuous_iff_continuousAt]
  intro p
  let T := |p.1|+1
  obtain ⟨K,hK,hbound⟩ := hk p T (by unfold T; positivity)
  obtain ⟨B,ω,hB,hY,hw,ho,hz,hm⟩ := P1S4Jet.modulus hK Y hy
  have hmod : ContinuousAt (modulus T B ω) 0 := by
    unfold modulus
    exact continuousAt_const.mul ((show ContinuousAt ω (T*B*0) by simpa using ho).comp
      (continuousAt_const.mul continuousAt_id))
  have hzero : modulus T B ω 0 = 0 := by simp [modulus,hz]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D : Set Trial := Icc (-T) T ×ˢ Set.pi univ (fun _ : ℝ => K)
  let F := fun w : Trial => (w.1,w.2 0)
  let bad := {w : Trial | ε ≤ dist (w.2 1) (Function.uncurry Φ p)}
  let S := F '' (D ∩ controls Y (modulus T B ω) 0 ∩ bad)
  have hd : IsCompact D := isCompact_Icc.prod (isCompact_univ_pi fun _ => hK)
  have hbad : IsClosed bad := isClosed_le continuous_const (by fun_prop)
  have hs : IsCompact S :=
    ((hd.inter_right (controls_closed hy _ _)).inter_right hbad).image (by unfold F; fun_prop)
  have hp : p ∉ S := by
    rintro ⟨⟨t,w⟩,⟨⟨_,hc⟩,he⟩,rfl⟩
    have h := P1Segment.endpoint Y Φ h0 hf w t (exact_path hmod hzero hc)
      (huniq (w 0))
    change ε ≤ dist (w 1) (Φ t (w 0)) at he
    rw [h,dist_self] at he
    exact hε.not_ge he
  have ht : ∀ᶠ q : ℝ × Pair in 𝓝 p, |q.1| < T :=
    (continuous_fst.abs.continuousAt).eventually
      (gt_mem_nhds (show |p.1| < T by unfold T; linarith))
  filter_upwards [hbound,ht,hs.isClosed.isOpen_compl.mem_nhds hp] with q hq htq hgood
  by_contra! he
  obtain ⟨w,hstart,hend,hw',hc⟩ := trial hw hB htq.le hY hm (hf q.2) hq
  apply hgood
  refine ⟨(q.1,w),⟨⟨⟨abs_le.mp htq.le,fun s _ => hw' s⟩,hc⟩,?_⟩,?_⟩
  · change ε ≤ dist (w 1) _
    rwa [hend]
  · simp [F,hstart,h0]

#print axioms control
#print axioms trial
#print axioms continuous
end Helmholtz.P1S4Graph
end
