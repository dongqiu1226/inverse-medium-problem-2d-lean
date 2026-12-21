import ScTubeGeometry

/-!
Lemma 4.2, lines 855–882. Choose radii, positive gaps and
transition width for every finite depth N. The original box
discarding distance and the endpoint tests are uniform in N.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


def layerGap (N : ℕ) (d : ℝ) := 2*d^2 / ((N:ℝ) + 2)
def layer (N j : ℕ) (d : ℝ) := 2*d^2 + ((j:ℝ) + 1)*layerGap N d
def maxRadius (d ε : ℝ) := 4*d^2 + 3*ε*d
def discardDist (d ε : ℝ) := 6*d^2 + 3*ε*d
def transitionWidth (N : ℕ) (d ε : ℝ) :=
  min (1/4:ℝ) (layerGap N d / (2*maxRadius d ε))

variable {N j : ℕ} {d ε s T r θ : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gap_positive (hd : 0 < d) (N : ℕ) : 0 < layerGap N d := by
  unfold layerGap
  positivity

theorem layer_lower (hd : 0 < d) (N j : ℕ) : 2*d^2 < layer N j d :=
  lt_add_of_pos_right _ (mul_pos (by positivity) (gap_positive hd N))

theorem layer_positive (hd : 0 < d) (N j : ℕ) : 0 < layer N j d :=
  lt_trans (by positivity) (layer_lower hd N j)

theorem layer_upper (hd : 0 < d) (hj : j ≤ N) : layer N j d < 4*d^2 := by
  have h : (j:ℝ)+1 < (N:ℝ)+2 := by
    have ht : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast hj
    linarith
  have he : ((N:ℝ)+2)*layerGap N d = 2*d^2 := by
    unfold layerGap
    field_simp
  unfold layer
  linarith [mul_lt_mul_of_pos_right h (gap_positive hd N)]

theorem layer_step (d : ℝ) (N j : ℕ) :
    layer N (j+1) d = layer N j d + layerGap N d := by
  unfold layer
  push_cast
  ring

theorem transition_choice (hd : 0 < d) (hε : 0 ≤ ε) (N : ℕ) :
    0 < transitionWidth N d ε ∧ transitionWidth N d ε < 1/2 ∧
    transitionWidth N d ε * maxRadius d ε < layerGap N d := by
  have hp : 0 < maxRadius d ε := by unfold maxRadius; positivity
  have hg := gap_positive hd N
  unfold transitionWidth
  refine ⟨lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < 2*maxRadius d ε)).mp
    (min_le_right (1/4:ℝ) (layerGap N d / (2*maxRadius d ε)))
  linarith

theorem interior_equal {a : ℝ → ℝ} (ha : TubeCutoff θ a) (b v z : V)
    (hr : 0 < tubeRadius r ε T s)
    (hz : ‖tubeOffset b v T s z‖ < (1-θ) * tubeRadius r ε T s) :
    moving a r ε T b v s z = 1 := by
  apply ha.inside
  rw [tubeRatio,div_le_iff₀ (sq_pos_of_pos hr),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hz.le 2

theorem active_radius {a : ℝ → ℝ} (ha : TubeCutoff θ a) (b v z : V)
    (hr : 0 < tubeRadius r ε T s)
    (hz : moving a r ε T b v s z ≠ 0) :
    ‖tubeOffset b v T s z‖ ≤ tubeRadius r ε T s := by
  apply shell_size b v z hr
  exact le_of_not_gt fun h => hz (ha.outside _ h.le)

theorem nested_margin (hd : 0 < d) (hε : 0 ≤ ε) (ht : T ≤ d) (hs : 0 ≤ s)
    (hj : j < N) :
    tubeRadius (layer N j d) ε T s <
      (1-transitionWidth N d ε)*tubeRadius (layer N (j+1) d) ε T s := by
  obtain ⟨hθ,_,htheta⟩ := transition_choice hd hε N
  have hu : tubeRadius (layer N (j+1) d) ε T s ≤ maxRadius d ε :=
    (radius_upper hε hs ht _).trans
      (add_le_add (layer_upper hd (show j+1 ≤ N from hj)).le le_rfl)
  have he : tubeRadius (layer N (j+1) d) ε T s =
      tubeRadius (layer N j d) ε T s + layerGap N d := by
    rw [layer_step,tubeRadius,tubeRadius]
    ring
  linarith [mul_le_mul_of_nonneg_left hu hθ.le]


theorem nested_neighborhood (hd : 0 < d) (hε : 0 ≤ ε) (ht : T ≤ d)
    (hs : s ∈ Icc 0 T) (hj : j < N) {a : ℝ → ℝ}
    (ha : TubeCutoff (transitionWidth N d ε) a) (b v z : V)
    (hz : z ∈ tsupport (moving a (layer N j d) ε T b v s)) :
    ∀ᶠ u in 𝓝 z, moving a (layer N (j+1) d) ε T b v s u = 1 := by
  have hc : Continuous (fun u : V => ‖tubeOffset b v T s u‖) := by
    unfold tubeOffset
    fun_prop
  have hp (i : ℕ) : 0 < tubeRadius (layer N i d) ε T s :=
    (layer_positive hd N i).trans_le (radius_lower hε hs.2 _)
  have hclosed : IsClosed {u : V | ‖tubeOffset b v T s u‖ ≤ tubeRadius (layer N j d) ε T s} :=
    isClosed_le hc continuous_const
  have hm : ‖tubeOffset b v T s z‖ ≤ tubeRadius (layer N j d) ε T s :=
    closure_minimal (fun u hu => active_radius ha b v u (hp j) hu) hclosed hz
  have hstrict := lt_of_le_of_lt hm (nested_margin hd hε ht hs.1 hj)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hstrict)] with u hu
  exact interior_equal ha b v u (hp _) hu

theorem target_plateau (hd : 0 < d) (hε : 0 ≤ ε) {a : ℝ → ℝ}
    (ha : TubeCutoff (transitionWidth N d ε) a) (b v z : V)
    (hz : ‖z-b‖ ≤ d^2) (T : ℝ) (j : ℕ) :
    moving a (layer N j d) ε T b v T z = 1 := by
  have hR : tubeRadius (layer N j d) ε T T = layer N j d := by simp [tubeRadius]
  refine interior_equal ha b v z (by rw [hR]; exact layer_positive hd _ _) ?_
  rw [hR,tubeOffset,sub_self,zero_smul,sub_zero]
  have h := (transition_choice hd hε N).2.1
  nlinarith [layer_lower hd N j,layer_positive hd N j]

theorem discarded_separation (hd : 0 < d) (hε : 0 ≤ ε) (ht : 0 ≤ T) (htd : T ≤ d)
    {a : ℝ → ℝ} (ha : TubeCutoff θ a) (b v z : V)
    (hdist : discardDist d ε < ‖z - b + T • v‖)
    (u w : V) (hu : ‖u-z‖ ≤ d^2) (hj : j ≤ N)
    (hw : moving a (layer N j d) ε T b v 0 w ≠ 0) :
    d^2 < ‖u-w‖ := by
  have hp := (layer_positive hd N j).trans_le (radius_lower hε ht _)
  have hr := (active_radius ha b v w hp hw).trans
    (radius_upper hε (le_refl (0:ℝ)) htd _)
  have he : z - b + T • v = (z-u) + (u-w) + tubeOffset b v T 0 w := by
    rw [tubeOffset,zero_sub,neg_smul,sub_neg_eq_add]
    abel
  have h := norm_add_le ((z-u)+(u-w)) (tubeOffset b v T 0 w)
  rw [← he] at h
  rw [norm_sub_rev] at hu
  unfold discardDist at hdist
  linarith [norm_add_le (z-u) (u-w),layer_upper hd hj]

#print axioms gap_positive
#print axioms layer_lower
#print axioms layer_positive
#print axioms layer_upper
#print axioms layer_step
#print axioms transition_choice
#print axioms interior_equal
#print axioms active_radius
#print axioms nested_margin
#print axioms nested_neighborhood
#print axioms target_plateau
#print axioms discarded_separation

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
