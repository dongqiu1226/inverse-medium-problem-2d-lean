import CloseLocal
import WFC1Compare

/-! Section 6.2, 2440–2458. Transport the near-source comparison to
the detector's patch b, using a disk restriction after the rigid motion.
The comparison is exact in L², including the truncation to the disk.
This module does not assume equality of two outgoing resolvents. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

theorem extend_sub_norm (u v : Waves area) :
    ‖zeroExtend u - zeroExtend v‖ = ‖u-v‖ := by
  let g := fun z : ℂ => inner ℝ (extendDisk u z - extendDisk v z)
    (extendDisk u z - extendDisk v z)
  have hzero : ∀ z ∉ Metric.closedBall (0:ℂ) 4, g z = 0 := by
    intro z hz
    have hn : ¬ ‖z‖ ≤ 4 := by simpa using hz
    simp [g,extendDisk,hn]
  have hs : ‖zeroExtend u - zeroExtend v‖^2 = ‖u-v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
    trans ∫ z, g z
    · apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (zeroExtend u) (zeroExtend v),
        MemLp.coeFn_toLp (extend_L2 u),MemLp.coeFn_toLp (extend_L2 v)] with z hs hu hv
      rw [hs,Pi.sub_apply,show zeroExtend u z = extendDisk u z from hu,
        show zeroExtend v z = extendDisk v z from hv]
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,← coord_area,
        coord_embed.measurableEmbedding.integral_map g]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u v] with z hz
      simp only [g,extend_at,hz,Pi.sub_apply,Function.comp_apply]
  nlinarith [norm_nonneg (zeroExtend u - zeroExtend v),norm_nonneg (u-v)]

theorem local_ae (L : ℝ) (j : ℕ) (u : Waves area) :
    (localSource L j u : ℂ → ℂ) =ᵐ[volume] fun z => extendDisk u ((move L)^[j] z) := by
  have h : (zeroExtend u : ℂ → ℂ) =ᵐ[Measure.map (move L)^[j] volume] extendDisk u := by
    rw [((move_area L).iterate j).map_eq]
    exact MemLp.coeFn_toLp (extend_L2 u)
  exact (Lp.coeFn_compMeasurePreserving _ ((move_area L).iterate j)).trans
    (ae_of_ae_map ((move_area L).iterate j).measurable.aemeasurable h)

theorem cut_ae_on_disk (L : ℝ) (b : ℕ) (v : GlobalWave) :
    ∀ᵐ z ∂(volume : Measure ℂ), (move L)^[b] z ∈ Metric.closedBall (0:ℂ) 4 →
      extendDisk (liftPatch L b v) ((move L)^[b] z) = v z := by
  have h : ∀ᵐ x ∂Measure.map coordinates area,
      extendDisk (liftPatch L b v) x = v ((back L)^[b] x) := by
    rw [coord_embed.measurableEmbedding.ae_map_iff]
    filter_upwards [lift_ae L b v] with z hz
    rw [extend_at]
    exact hz
  rw [coord_area,ae_restrict_iff' measurableSet_closedBall] at h
  have h' : ∀ᵐ x ∂Measure.map (move L)^[b] volume,
      x ∈ Metric.closedBall (0:ℂ) 4 → extendDisk (liftPatch L b v) x =
        v ((back L)^[b] x) := by
    rw [((move_area L).iterate b).map_eq]
    exact h
  filter_upwards [ae_of_ae_map ((move_area L).iterate b).measurable.aemeasurable h'] with z hz
  intro hmem
  exact (hz hmem).trans (congrArg v
    ((show Function.LeftInverse (back L) (move L) from inverse_move L).iterate b z))

def aligned (L : ℝ) (j b : ℕ) (u : Waves area) : Waves area :=
  liftPatch L b (localSource L j u)

theorem aligned_bound (L : ℝ) (j b : ℕ) (u : Waves area) :
    ‖aligned L j b u‖ ≤ ‖u‖ := by
  have h₀ : zeroExtend 0 = 0 := by
    apply Lp.ext
    have he : ∀ᵐ z ∂Measure.map coordinates area, extendDisk 0 z = 0 := by
      rw [coord_embed.measurableEmbedding.ae_map_iff]
      filter_upwards [Lp.coeFn_zero ℂ 2 area] with z hz
      rw [extend_at]
      exact hz
    rw [coord_area,ae_restrict_iff' measurableSet_closedBall] at he
    filter_upwards [MemLp.coeFn_toLp (extend_L2 0),he,Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz h h'
    rw [show zeroExtend 0 z = extendDisk 0 z from hz,h']
    by_cases hm : z ∈ Metric.closedBall (0:ℂ) 4
    · exact h hm
    · simp [extendDisk,hm]
  have he := extend_sub_norm u 0
  rw [h₀,sub_zero,sub_zero] at he
  unfold aligned
  refine ((liftPatch L b).le_opNorm (localSource L j u)).trans ?_
  refine (mul_le_mul_of_nonneg_right (lift_contract _ _) (norm_nonneg _)).trans ?_
  rw [one_mul,localSource,(shiftForward L j).norm_map,he]

theorem relabel (L : ℝ) {i j a b : ℕ} (h : i+b = a+j) (z : ℂ) :
    (move L)^[j] ((back L)^[b] z) = (move L)^[i] ((back L)^[a] z) := by
  have hi : Function.LeftInverse (move L) (back L) := move_inverse L
  have hj : Function.LeftInverse (back L) (move L) := inverse_move L
  apply (hi.iterate (i+j)).injective
  have cancel (l m n : ℕ) :
      (back L)^[l+m] ((move L)^[m] ((back L)^[n] z)) = (back L)^[l+n] z := by
    rw [Function.iterate_add_apply,hj.iterate m _,← Function.iterate_add_apply]
  refine (cancel i j b).trans ?_
  rw [h,Nat.add_comm a j,Nat.add_comm i j]
  exact (cancel j i a).symm

theorem strip_moves_stay {r j b : ℕ} (hj : j < 2^r) (hb : b < 2^r)
    (z : ℂ) (hz : ‖z‖ ≤ 5/2) :
    (move (spacing r))^[j] ((back (spacing r))^[b] z) ∈ Metric.closedBall (0:ℂ) 4 := by
  have aux (f : ℂ → ℂ) (hf : ∀ x, ‖f x‖ ≤ ‖x‖ + spacing r)
      (x : ℂ) (i : ℕ) (hi : i < 2^r) : ‖f^[i] x‖ ≤ ‖x‖ + 1/8 := by
    have hh (m : ℕ) : ‖f^[m] x‖ ≤ ‖x‖ + m * spacing r := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,← add_assoc]
        exact (hf _).trans (add_le_add ih le_rfl)
    refine (hh i).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ (2:ℝ)^r by exact_mod_cast hi.le)
      (spacing_pos r).le).trans_eq (spacing_bound r).1
  have hm (x : ℂ) : ‖move (spacing r) x‖ ≤ ‖x‖ + spacing r := by
    simpa [move, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (spacing_pos r)] using
      norm_add_le (conj x) ((spacing r):ℂ)
  have hn (x : ℂ) : ‖back (spacing r) x‖ ≤ ‖x‖ + spacing r := by
    simpa [back,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (spacing_pos r)] using
      norm_add_le (conj x) (-((spacing r):ℂ))
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (aux _ hm _ j hj).trans (by linarith [aux _ hn z b hb])

theorem translated_source {r i j a b : ℕ} (hj : j < 2^r) (hb : b < 2^r)
    (he : i+b = a+j) (y : GlobalWave) :
    ∀ᵐ x ∂area, ‖coordinates x‖ ≤ 5/2 →
      aligned (spacing r) j b (liftPatch (spacing r) i y) x =
        liftPatch (spacing r) a y x := by
  let L := spacing r
  have h : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Metric.closedBall (0:ℂ) 4 →
      extendDisk (liftPatch L i y) z = y ((back L)^[i] z) := by
    rw [← ae_restrict_iff' measurableSet_closedBall,← coord_area,
      coord_embed.measurableEmbedding.ae_map_iff]
    filter_upwards [lift_ae L i y] with z hz
    rw [extend_at]
    exact hz
  let T := (move L)^[j] ∘ (back L)^[b]
  have hm : MeasurePreserving T volume volume :=
    ((move_area L).iterate j).comp ((back_area L).iterate b)
  have hh : ∀ᵐ z ∂Measure.map coordinates area, T z ∈ Metric.closedBall (0:ℂ) 4 →
      extendDisk (liftPatch L i y) (T z) = y ((back L)^[i] (T z)) := by
    rw [coord_area]
    apply ae_restrict_of_ae
    have hh' : ∀ᵐ z ∂Measure.map T volume, z ∈ Metric.closedBall (0:ℂ) 4 →
        extendDisk (liftPatch L i y) z = y ((back L)^[i] z) := by
      rw [hm.map_eq]
      exact h
    exact ae_of_ae_map hm.measurable.aemeasurable hh'
  filter_upwards [lift_rep L b (local_ae L j (liftPatch L i y)),lift_ae L a y,
    ae_of_ae_map coordinates.continuous.aemeasurable hh] with x h₁ h₂ h₃
  intro hx
  refine h₁.trans (Eq.trans (h₃ (strip_moves_stay hj hb _ hx)) ?_)
  refine Eq.trans ?_ h₂.symm
  unfold T
  rw [Function.comp_apply,relabel L he]
  exact congrArg y ((show Function.LeftInverse (back L) (move L) from inverse_move L).iterate i _)

variable {r p : ℕ} (h : LensData r p)

theorem pull_to_target (N : ℝ) {j b : ℕ} (hj : j < 2^r) (hb : b < 2^r)
    (u : Waves area) :
    incoming r (spacing r) (panels h N) u j =
      incoming r (spacing r) (panels h N) (aligned (spacing r) j b u) b := by
  obtain ⟨bg,_,_,_,_,hc,_⟩ := disk_margin h
  have hi := pieces_inside r h.W chart (diskModel h.model) h.W_pos rfl bg hc b
  apply Lp.ext
  filter_upwards [unsigned_source r h.W (diskModel h.model) h.W_pos rfl (disk_frequency h) N hj u,
    unsigned_source r h.W (diskModel h.model) h.W_pos rfl (disk_frequency h) N hb
      (aligned (spacing r) j b u),
    cut_ae_on_disk (spacing r) b (localSource (spacing r) j u),
    local_ae (spacing r) j u] with z h₁ h₂ h₃ h₄
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  by_cases hz : rippleAt r h.W N z = 0
  · simp [hz]
  have hmem : (move (spacing r))^[b] z ∈ Metric.closedBall (0:ℂ) 4 := by
    have hn : (disk_pieces h b).Q N ((move (spacing r))^[b] z) ≠ 0 := by
      rw [disk_pieces,same_ripple r h.W (diskModel h.model) h.W_pos rfl (disk_frequency h) N hb]
      rcases sign_unit r b hb with hs | hs <;> simp [hs,hz]
    have hh : (disk_pieces h b).χ ((move (spacing r))^[b] z) ≠ 0 := by
      intro hχ
      apply hn
      change (disk_pieces h b).χ _ * Real.cos _ = 0
      rw [hχ,zero_mul]
    have hsmall := (hi _ (subset_tsupport _ hh)).1
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  simp only [aligned,h₃ hmem,h₄]

theorem near_norm (N : ℝ) {j b : ℕ} (hj : j < 2^r) (hb : b < 2^r)
    (u v : Waves area) :
    ‖incoming r (spacing r) (panels h N) u j - incoming r (spacing r) (panels h N) v b‖ =
    ‖panels h N b (aligned (spacing r) j b u) - panels h N b v‖ := by
  rw [pull_to_target h N hj hb u,incoming,incoming,← smul_sub,localSource,localSource,
    ← map_sub]
  rcases sign_unit r b hb with hs | hs <;>
    simp only [hs,neg_smul,one_smul,norm_neg,LinearIsometry.norm_map,extend_sub_norm]


theorem near_of_disk (N : ℝ) (G : LocalOp) (rev : Bool) (y : GlobalWave) (ε : ℝ)
    (hd : ∀ i < 2^r, ∀ j < 2^r, follows rev i j → i ≤ j+1 → j ≤ i+1 →
      ∀ a < 2^r, ∀ b < 2^r, i+b = a+j →
        ‖panels h N b (aligned (spacing r) j b (G (liftPatch (spacing r) i y)) -
          G (liftPatch (spacing r) a y))‖ ≤ ε) :
    NearSource r (panels h N) G rev y ε := by
  intro i hi j hj hf hi' hj' a ha b hb he
  unfold traceAt
  rw [near_norm h N hj hb,← map_sub]
  exact hd i hi j hj hf hi' hj' a ha b hb he

theorem panel_locality {b : ℕ} {u v : Waves area} (N : ℝ)
    (he : ∀ᵐ x ∂area, coordinates x ∈ tsupport (disk_pieces h b).χ → u x = v x) :
    panels h N b u = panels h N b v := by
  apply Lp.ext
  filter_upwards [pointwise_ae area (waveValue coordinates (disk_pieces h b) N) u,
    pointwise_ae area (waveValue coordinates (disk_pieces h b) N) v,he] with x hu hv hx
  refine hu.trans (Eq.trans ?_ hv.symm)
  by_cases hl : coordinates x ∈ tsupport (disk_pieces h b).χ
  · rw [hx hl]
  · simp [waveValue,((disk_pieces h b).q_locally_zero hl N).1]

/- Apply the homogeneous strip comparison to the actual shifted field.
U can be smoothly cut off away from the patch, so no global weak
equation is required of the discontinuous zero extension. The local
source identity is proved above. The two weak equations and the
incoming section remain explicit. Neither the size nor the growth rate of N is restricted. -/
set_option maxHeartbeats 2500000 in
theorem trace_comparison (lee : LeeFlow (Phase ℂ))
    {t N : ℕ → ℝ} {G : ℕ → LocalOp} {y : ℕ → GlobalWave}
    {i j a b : ℕ} (hj : j < 2^r) (hb : b < 2^r)
    (hindex : i+b = a+j)
    {g f U : ℕ → Waves area} {A : Op ℂ LocalOp}
    {e d : ℂ} {l u w c σ z : ℝ}
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1)
    (ha : StrictAnti t) (hl : Tendsto t atTop (𝓝 0))
    (hp : LocalPrinciple A lee) (hL : Localization A)
    (hs : (diskModel h.model).Channel e d l u w c)
    (hσ : |σ| = 1) (hr : z ∈ Ioo l u)
    (hdisc : ∀ x, InStrip e d x l u w → ‖x‖ ≤ 5/2)
    (hf : Moderate t f) (hg : Moderate t g)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    (hside : ∀ x ∈ tsupport (disk_pieces h b).χ, σ*z < σ*inner ℝ e x)
    (hdata :
      let M := diskModel h.model
      let V := fun m => G m (liftPatch (spacing r) a (y m))
      (∀ m, ∀ᵐ x ∂area, coordinates x ∈ tsupport (disk_pieces h b).χ →
        U m x = aligned (spacing r) j b (G m (liftPatch (spacing r) i (y m))) x) ∧
      Moderate t U ∧ Moderate t V ∧
      (∀ m, Weak insertTest (freeDifferential (t m)) (baseOp area coordinates M) (U m) (f m)) ∧
      (∀ m, Weak insertTest (freeDifferential (t m)) (baseOp area coordinates M) (V m) (g m)) ∧
      (∀ m, ∀ᵐ x ∂area, InStrip e d (coordinates x) l u w →
        f m x = aligned (spacing r) j b (liftPatch (spacing r) i (y m)) x ∧
        g m x = liftPatch (spacing r) a (y m) x) ∧
      (∀ x : ℂ × ℂ, InStrip e d x.1 l u w → c ≤ σ * inner ℝ e x.2 →
        inner ℝ e x.1 = z → x ∉ WF A t U ∧ x ∉ WF A t V) ∧
      Directional M A t U e d l u w σ c ∧ Directional M A t V e d l u w σ c) :
    Negligible t (fun m =>
      traceAt r (panels h (N m)) (G m) i (y m) j -
      traceAt r (panels h (N m)) (G m) a (y m) b) := by
  obtain ⟨hagree,hu,hv,he,he',hsrc,hclear,du,dv⟩ := hdata
  have bg := (disk_margin h).1
  have hin := pieces_inside r h.W chart (diskModel h.model) h.W_pos rfl bg hs b
  have hmatch (m : ℕ) : ∀ᵐ x ∂area, InStrip e d (coordinates x) l u w → f m x = g m x := by
    filter_upwards [hsrc m,translated_source hj hb hindex (y m)] with x hf heq
    intro hx
    exact (hf hx).1.trans ((heq (hdisc _ hx)).trans (hf hx).2.symm)
  have hemit := compare_patch (diskModel h.model) lee bg ht ht' ha hl hp hL hs hσ hr
    hdisc hu hv hf hg he he' hmatch hclear h₁ h₂ h₃ du dv (disk_pieces h b) hin hside N
  intro s
  obtain ⟨C,HC⟩ := hemit s
  refine ⟨C,?_⟩
  filter_upwards [HC] with m hm
  unfold traceAt
  rw [near_norm h (N m) hj hb,← panel_locality h (N m) (hagree m)]
  exact hm

end Helmholtz.Instability.P1HS.Cone.WFC1
end
