import HourFFourier

/-! The source cone is stable under replanting a trace at an arbitrary
valid label. The sign of the multiplier is kept. Pointwise selection of
a path may depend on the frequency, so that a fixed path lemma alone
would not imply the desired uniform estimate. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {r p i j a b : ℕ} {h : LensData r p} {F : ℝ → DiskOp}
    {A : Op ℂ LocalOp} {q : Bool → Slice ℂ} {lee : LeeFlow (Phase ℂ)}
    {B : ℂ → ℂ} {rev : Bool} {c l : ℝ} {N k t : ℕ → ℝ}
    {u v w : ℕ → Waves area}

abbrev scale (k : ℕ → ℝ) := fun m => (k m)⁻¹
abbrev operators (F : ℝ → DiskOp) (k : ℕ → ℝ) := fun m => F (k m)

structure Optics (F : ℝ → DiskOp) (A : Op ℂ LocalOp) (lee : LeeFlow (Phase ℂ))
    (B : ℂ → ℂ) : Prop where
  test : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A
  zero : ZeroEstimate A
  principle : LocalPrinciple A lee
  loc : Localization A
  pseudo : Pseudolocal A
  outgoing : Hankel.Outgoing B
  normal : Normalized B
  fundamental : Fundamental B
  free : ∀ s : ℝ, 1 ≤ s →
    Represents area (F s) (radial coordinates s⁻¹ B) ∧ GPSDirect s⁻¹ (F s)
  interior : InteriorRegularity
  green : GreenTesting
  plancherel : GradientPlancherel

structure Aperture (h : LensData r p) (q : Bool → Slice ℂ) (rev : Bool) (c l : ℝ) : Prop where
  chan : (medium h).Channel east north (-(1/4)) (1/4) (height h) c
  lower : c ≤ l
  regular : ContDiff ℝ ∞ (q rev)
  compact : HasCompactSupport (q rev)
  cone : ∀ x ∈ tsupport (q rev), l ≤ orient rev * inner ℝ east x.2

structure Mesh (N k : ℕ → ℝ) : Prop where
  large : ∀ m, 1 ≤ k m
  anti : StrictAnti (scale k)
  zero : Tendsto (scale k) atTop (𝓝 0)
  slow : Tendsto (fun m => scale k m * N m) atTop (𝓝 0)

theorem Mesh.pos (d : Mesh N k) (m : ℕ) : 0 < scale k m :=
  inv_pos.mpr (zero_lt_one.trans_le (d.large m))

theorem Mesh.upper (d : Mesh N k) (m : ℕ) : scale k m ≤ 1 :=
  inv_le_one_of_one_le₀ (d.large m)

theorem mesh_of_window (hh : ∀ m, 1 ≤ N m ∧ (N m)^2 ≤ k m)
    (hN : Tendsto N atTop atTop) (ha : StrictAnti (scale k))
    (hz : Tendsto (scale k) atTop (𝓝 0)) : Mesh N k := by
  have hk (m : ℕ) : 1 ≤ k m := (one_le_pow₀ (hh m).1).trans (hh m).2
  refine ⟨hk,ha,hz,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hN) ?_ ?_
  · intro m
    exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hk m))) (zero_le_one.trans (hh m).1)
  intro m
  have hp := zero_lt_one.trans_le (hh m).1
  have hp' := zero_lt_one.trans_le (hk m)
  change (k m)⁻¹ * N m ≤ (N m)⁻¹
  rw [← one_div,div_mul_eq_mul_div,one_mul,← one_div]
  exact (div_le_div_iff₀ hp' hp).mpr (by simpa [pow_two] using (hh m).2)

abbrev Rays (h : LensData r p) (A : Op ℂ LocalOp) (t : ℕ → ℝ) (rev : Bool)
    (l : ℝ) (u : ℕ → Waves area) :=
  Directional (medium h) A t u east north (-(1/4)) (1/4) (height h) (orient rev) l

structure Source (h : LensData r p) (A : Op ℂ LocalOp) (t : ℕ → ℝ)
    (rev : Bool) (l : ℝ) (i : ℕ) (u : ℕ → Waves area) : Prop where
  bound : Moderate t u
  support : ∀ m, ∀ᵐ x ∂area, coordinates x ∉ tsupport (disk_pieces h i).χ → u m x = 0
  rays : ∀ x ∈ WF A t u, ‖x.1‖ ≤ 5/2 → x.1 ∈ tsupport (disk_pieces h i).χ ∧
    (medium h).Char x ∧ l ≤ orient rev * inner ℝ east x.2

theorem Aperture.inside (s : Aperture h q rev c l) (i : ℕ) :
    PatchInside east north (-(1/8)) (1/8) (height h) (disk_pieces h i) :=
  pieces_inside r h.W chart (medium h) h.W_pos rfl (disk_margin h).1 (narrow h s.chan) i

theorem Source.shaded (S : Source h A t rev l i u) (s : Aperture h q rev c l) (m : ℕ) :
    sourceCut (u m) = u m := by
  apply Lp.ext
  filter_upwards [pointwise_ae area (shading coordinates) (u m),S.support m] with x hx hs
  rw [sourceCut,hx]
  by_cases hm : coordinates x ∈ tsupport (disk_pieces h i).χ
  · rw [shade_value coordinates (s.inside i _ hm).1,one_mul]
  rw [hs hm,mul_zero]

theorem Source.cone (S : Source h A t rev l i u) (s : Aperture h q rev c l) :
    ∀ x ∈ WF A t u, ‖x.1‖ ≤ 5/2 → plateau h x.1 ∧
      (medium h).Char x ∧ l ≤ orient rev * inner ℝ east x.2 := by
  intro x hx hd
  obtain ⟨hs,hh⟩ := S.rays x hx hd
  exact ⟨tube_plateau h (s.inside i _ hs).2,hh⟩

theorem Source.phase (S : Source h A t rev l i u) (z : ℕ → ℂ)
    (hz : ∀ m, ‖z m‖ = 1) :
    Source h A t rev l i (fun m => z m • u m) := by
  constructor
  · obtain ⟨d,C,hC,h⟩ := S.bound
    refine ⟨d,C,hC,h.mono fun m hm => ?_⟩
    rw [norm_smul,hz,one_mul]
    exact hm
  · intro m
    filter_upwards [S.support m,Lp.coeFn_smul (z m) (u m)] with x hx hs
    intro hn
    rw [hs,Pi.smul_apply,hx hn,smul_zero]
  intro x hx hd
  apply S.rays x _ hd
  intro ho
  apply hx
  obtain ⟨a,ha,hc,he,hn⟩ := ho
  refine ⟨a,ha,hc,he,fun d => ?_⟩
  obtain ⟨C,hC⟩ := hn d
  refine ⟨C,hC.mono fun m hm => ?_⟩
  simp only [map_smul,norm_smul,hz,one_mul]
  exact hm

theorem silent_choice (ht : ∀ m, 0 < t m) (hw : ∀ m, w m = u m ∨ w m = v m)
    {x : ℂ × ℂ} (hu : silent t u x) (hv : silent t v x) : silent t w x := by
  obtain ⟨d,hd,H⟩ := hu
  obtain ⟨e,he,G⟩ := hv
  refine ⟨min d e,lt_min hd he,?_⟩
  intro φ hφ hc hs n
  obtain ⟨C,hC⟩ := H φ hφ hc (hs.trans (Metric.ball_subset_ball (min_le_left _ _))) n
  obtain ⟨D,hD⟩ := G φ hφ hc (hs.trans (Metric.ball_subset_ball (min_le_right _ _))) n
  refine ⟨|C|+|D|,?_⟩
  filter_upwards [hC,hD] with m hm hm'
  intro ξ hξ
  have hh := hm ξ (Metric.ball_subset_ball (min_le_left _ _) hξ)
  have hh' := hm' ξ (Metric.ball_subset_ball (min_le_right _ _) hξ)
  have hp := ht m
  rcases hw m with hm₀|hm₀
  · rw [hm₀]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C,abs_nonneg D])
      (by positivity))
  · rw [hm₀]
    exact hh'.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D,abs_nonneg C])
      (by positivity))

theorem Source.choice (S : Source h A (scale k) rev l i u)
    (T : Source h A (scale k) rev l i v) (d : Mesh N k) (hL : Localization A)
    (hw : ∀ m, w m = u m ∨ w m = v m) : Source h A (scale k) rev l i w := by
  have hm : Moderate (scale k) w := by
    obtain ⟨n,C,hC,H⟩ := S.bound
    obtain ⟨j,D,hD,G⟩ := T.bound
    refine ⟨n+j,C+D,add_nonneg hC hD,?_⟩
    filter_upwards [H,G] with m hm hm'
    have hp := d.pos m
    have hb (a : ℕ) (ha : a ≤ n+j) : (scale k m ^ a)⁻¹ ≤ (scale k m ^ (n+j))⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_of_le_one hp.le (d.upper m) ha)
    rcases hw m with e|e
    · rw [e]
      exact hm.trans (mul_le_mul (le_add_of_nonneg_right hD) (hb n (by omega)) (by positivity)
        (add_nonneg hC hD))
    · rw [e]
      exact hm'.trans (mul_le_mul (le_add_of_nonneg_left hC) (hb j (by omega)) (by positivity)
        (add_nonneg hC hD))
  refine ⟨hm,?_,?_⟩
  · intro m
    rcases hw m with e|e
    · rw [e]; exact S.support m
    · rw [e]; exact T.support m
  intro x hx hd
  by_cases hu : x ∈ WF A (scale k) u
  · exact S.rays x hu hd
  by_cases hv : x ∈ WF A (scale k) v
  · exact T.rays x hv hd
  have h₀ (a : ℕ → Waves area) (ha : Moderate (scale k) a) :=
    hL _ d.pos d.anti d.zero a ha x (by linarith)
  exact False.elim ((h₀ w hm).mpr (silent_choice d.pos hw ((h₀ u S.bound).mp hu)
    ((h₀ v T.bound).mp hv)) hx)

theorem rays_aligned (d : Mesh N k) (hL : Localization A)
    (hj : j < 2^r) (hb : b < 2^r) (hu : Moderate (scale k) u)
    (hd : Rays h A (scale k) rev l u) :
    Directional (medium h) A (scale k) (fun m => aligned (spacing r) j b (u m))
      east north (-(1/8)) (1/8) (height h) (orient rev) l := by
  intro x hx hx' hzone
  have hzone' := shift_plateau h hj hb hzone
  have hsize := compact_axis h hzone'
  have hw := wf_align r j b d.pos d.anti d.zero hL hu hx' hsize hx
  obtain ⟨hc,hh⟩ := hd _ hw hsize hzone'
  simp only [Model.Char,tangent_norm,shift_medium h hj hb hzone,east_eq,tangent_re] at hc hh ⊢
  exact ⟨hc,hh⟩

theorem source_from_trace (d : Mesh N k) (hL : Localization A)
    (s : Aperture h q rev c l) (hj : j < 2^r) (hb : b < 2^r)
    (hu : Moderate (scale k) u) (hd : Rays h A (scale k) rev l u) :
    Source h A (scale k) rev l b (fun m =>
      liftPatch (spacing r) b (incoming r (spacing r) (panels h (N m)) (u m) j)) := by
  let v := fun m => aligned (spacing r) j b (u m)
  have hm : Moderate (scale k) v := mod_align r j b hu
  have hr := rays_aligned d hL hj hb hu hd
  have hs : Source h A (scale k) rev l b (emit (disk_pieces h b) N v) := by
    refine ⟨wave_mod _ _ d.pos hm,?_,?_⟩
    · intro m
      filter_upwards [pointwise_ae area (waveValue coordinates (disk_pieces h b) (N m))
        (v m)] with x hx
      intro hn
      rw [emit,waveOp,hx]
      simp [waveValue,((disk_pieces h b).q_locally_zero hn _).1]
    intro x hx hx'
    obtain ⟨hp,hw⟩ := wave_front (disk_pieces h b) (N:=N) d.pos d.anti d.zero d.slow hL
      hm (x:=x) (by linarith) hx
    exact ⟨hp,hr x hw (s.inside b _ hp).1 (s.inside b _ hp).2⟩
  have he (m : ℕ) :
      liftPatch (spacing r) b (incoming r (spacing r) (panels h (N m)) (u m) j) =
        ((sgn r b : ℤ) : ℂ) • emit (disk_pieces h b) N v m := by
    rw [pull_to_target h (N m) hj hb,incoming,map_zsmul,source_recover]
    change sgn r b • panels h (N m) b (v m) = ((sgn r b : ℤ) : ℂ) • panels h (N m) b (v m)
    rcases sign_unit r b hb with e|e <;> simp [e]
  simp_rw [he]
  exact hs.phase _ (fun _ => by rcases sign_unit r b hb with e|e <;> simp [e])

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
