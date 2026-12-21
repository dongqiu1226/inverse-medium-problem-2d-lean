import HourFRates

/-! Actual uniformly bounded observers on L². The detector uses a
compact rectangle which contains the reset support, without dividing
by the spatial envelope or by the oscillatory cosine. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

theorem ext_zero_global (u : Waves area) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∉ Metric.closedBall (0:ℂ) 4 → zeroExtend u z = 0 := by
  filter_upwards [MemLp.coeFn_toLp (extend_L2 u)] with z hz
  intro h
  rw [show zeroExtend u z = extendDisk u z from hz,extendDisk,dif_neg h]

theorem ext_unique {f : GlobalWave} {u : Waves area} (h : cutDisk f = u)
    (hz : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ Metric.closedBall (0:ℂ) 4 → f z = 0) :
    zeroExtend u = f := by
  have he : ∀ᵐ z ∂Measure.map coordinates area, extendDisk u z = f z := by
    rw [coord_embed.measurableEmbedding.ae_map_iff]
    filter_upwards [cut_disk_ae f] with x hx
    rw [extend_at,← h]
    exact hx
  rw [coord_area,ae_restrict_iff' measurableSet_closedBall] at he
  apply Lp.ext
  filter_upwards [he,hz,ext_zero_global u,MemLp.coeFn_toLp (extend_L2 u)] with z he hz h₀ hu
  by_cases hh : z ∈ Metric.closedBall (0:ℂ) 4
  · exact (show zeroExtend u z = extendDisk u z from hu).trans (he hh)
  exact (h₀ hh).trans (hz hh).symm

def extLinear : Waves area →ₗ[ℂ] GlobalWave where
  toFun := zeroExtend
  map_add' := by
    intro u v
    refine ext_unique ?_ ?_
    · rw [map_add,cut_extend,cut_extend]
    filter_upwards [Lp.coeFn_add (zeroExtend u) (zeroExtend v),ext_zero_global u,
      ext_zero_global v] with z hz hu hv
    intro hn
    rw [hz,Pi.add_apply,hu hn,hv hn,zero_add]
  map_smul' := by
    intro c u
    change zeroExtend (c • u) = c • zeroExtend u
    refine ext_unique ?_ ?_
    · rw [map_smul,cut_extend]
    filter_upwards [Lp.coeFn_smul c (zeroExtend u),ext_zero_global u] with z hz hu
    intro hn
    rw [hz,Pi.smul_apply,hu hn,smul_zero]

theorem extend_norm (u : Waves area) : ‖zeroExtend u‖ = ‖u‖ := by
  have he : zeroExtend 0 = 0 := map_zero extLinear
  simpa only [he,sub_zero] using extend_sub_norm u 0

def localOp (r i : ℕ) : Waves area →L[ℂ] GlobalWave :=
  (shiftForward (spacing r) i).toContinuousLinearMap.comp
    (extLinear.mkContinuous 1 (fun u => by rw [one_mul];exact (extend_norm u).le))

theorem local_norm (r i : ℕ) (u : Waves area) : ‖localOp r i u‖ = ‖u‖ :=
  (LinearIsometry.norm_map (shiftForward (spacing r) i) (zeroExtend u)).trans (extend_norm u)

variable {r p i j : ℕ} (h : LensData r p)

def rect (f : GlobalWave) : GlobalWave :=
  (MemLp.indicator (port_closed h 0).measurableSet (Lp.memLp f)).toLp _

theorem rect_ae (f : GlobalWave) :
    (rect h f : ℂ → ℂ) =ᵐ[volume] (port h 0).indicator (fun z => f z) :=
  (MemLp.indicator (port_closed h 0).measurableSet (Lp.memLp f)).coeFn_toLp

def rectLinear : GlobalWave →ₗ[ℂ] GlobalWave where
  toFun := rect h
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [rect_ae h (f+g),rect_ae h f,rect_ae h g,Lp.coeFn_add f g,
      Lp.coeFn_add (rect h f) (rect h g)] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃]
    by_cases hz : z ∈ port h 0
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact h₄
    · simp [Set.indicator,hz]
  map_smul' := by
    intro c f
    change rect h (c • f) = c • rect h f
    apply Lp.ext
    filter_upwards [rect_ae h (c • f),rect_ae h f,Lp.coeFn_smul c f,
      Lp.coeFn_smul c (rect h f)] with z h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.smul_apply,h₂]
    by_cases hz : z ∈ port h 0 <;> simp [Set.indicator,hz,h₃]

def rectOp : GlobalWave →L[ℂ] GlobalWave :=
  (rectLinear h).mkContinuous 1 (by
    intro f
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [rect_ae h f] with z hz
    change ‖rect h f z‖ ≤ _
    rw [hz]
    by_cases hm : z ∈ port h 0 <;> simp [Set.indicator,hm])

theorem rect_equal {f g : GlobalWave}
    (he : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ port h 0 → f z = g z) :
    rectOp h f = rectOp h g := by
  apply Lp.ext
  filter_upwards [rect_ae h f,rect_ae h g,he] with z hf hg hz
  change rect h f z = rect h g z
  rw [hf,hg]
  by_cases hm : z ∈ port h 0
  · rw [Set.indicator_of_mem hm,Set.indicator_of_mem hm,hz hm]
  simp [Set.indicator,hm]

abbrev Read := Waves area →L[ℂ] GlobalWave

def Observes (K : Set ℂ) (T : Read) : Prop :=
  ∀ u v : Waves area, (∀ᵐ x ∂area, coordinates x ∈ K → u x = v x) → T u = T v

def panelRead (N : ℝ) (i : ℕ) : Read :=
  sgn r i • (localOp r i).comp (panels h N i)

theorem panel_observes (N : ℝ) (i : ℕ) : Observes (port h i) (panelRead h N i) := by
  intro u v he
  have hh := panel_locality h (b:=i) N (he.mono (fun _ hx hz => hx (patch_port h i hz)))
  simp only [panelRead,smul_apply,comp_apply,hh]

theorem panel_moderate (N t : ℕ → ℝ) (hi : i < 2^r) :
    Moderate t (fun m => panelRead h (N m) i) := by
  obtain ⟨C,hC,hb⟩ := fixed_bound (disk_pieces h i)
  refine ⟨0,C,hC,Eventually.of_forall fun m => ?_⟩
  rw [pow_zero,inv_one,mul_one]
  apply opNorm_le_bound _ hC
  intro v
  have hn : ‖panelRead h (N m) i v‖ = ‖panels h (N m) i v‖ := by
    rcases sign_unit r i hi with e|e <;> simp [panelRead,e,local_norm]
  rw [hn]
  exact ((panels h (N m) i).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))

def rectRead (i : ℕ) : Read := (rectOp h).comp (localOp r i)

theorem rect_observes (i : ℕ) : Observes (port h i) (rectRead h i) := by
  intro u v he
  have hh : ∀ᵐ z ∂Measure.map coordinates area, z ∈ port h i → extendDisk u z = extendDisk v z := by
    rw [coord_embed.measurableEmbedding.ae_map_iff]
    filter_upwards [he] with x hx
    rw [extend_at,extend_at]
    exact hx
  rw [coord_area,ae_restrict_iff' measurableSet_closedBall] at hh
  have hg : ∀ᵐ z ∂Measure.map (move (spacing r))^[i] volume, z ∈ port h i →
      extendDisk u z = extendDisk v z := by
    rw [((move_area (spacing r)).iterate i).map_eq]
    filter_upwards [hh] with z hz
    intro hp
    by_cases hd : z ∈ Metric.closedBall (0:ℂ) 4
    · exact hz hd hp
    simp [extendDisk,hd]
  apply rect_equal h
  filter_upwards [local_ae (spacing r) i u,local_ae (spacing r) i v,
    ae_of_ae_map ((move_area (spacing r)).iterate i).measurable.aemeasurable hg] with z hu hv hz
  intro hm
  exact hu.trans ((hz ((port_pull h i z).mpr hm)).trans hv.symm)

theorem rect_relabel (hj : j < 2^r) (i : ℕ) (u : Waves area) :
    rectRead h j (aligned (spacing r) i j u) = rectRead h i u := by
  apply rect_equal h
  filter_upwards [local_ae (spacing r) j (aligned (spacing r) i j u),
    cut_ae_on_disk (spacing r) j (localSource (spacing r) i u)] with z hu hv
  intro hz
  have hh := compact_axis h (tube_plateau h (port_tube h hj ((port_pull h j z).mpr hz)))
  exact hu.trans (hv (by rw [Metric.mem_closedBall,dist_zero_right];linarith))

theorem panel_relabel (hi : i < 2^r) (hj : j < 2^r) (N : ℝ) (u : Waves area) :
    panelRead h N j (aligned (spacing r) i j u) = panelRead h N i u :=
  (pull_to_target h N hi hj u).symm

theorem incoming_port (N : ℝ) (u : Waves area) (hi : i < 2^r) :
    ∀ᵐ z ∂(volume : Measure ℂ), incoming r (spacing r) (panels h N) u i z ≠ 0 →
      z ∈ port h 0 := by
  filter_upwards [unsigned_source r h.W (medium h) h.W_pos rfl (disk_frequency h) N hi u]
    with z hz
  intro hn
  have hr : rippleAt r h.W N z ≠ 0 := by
    intro he
    apply hn
    exact hz.trans (by rw [he,Complex.ofReal_zero,zero_mul])
  have hp : lensPatch r h.W 0 (chart.symm z) ≠ 0 := left_ne_zero_of_mul hr
  have hx := patch_bounds h.W_pos hp
  exact ⟨hx.1.trans (by linarith [spacing_pos r]),hx.2.2.trans (by linarith [h.W_pos])⟩

theorem orbit_port {N k : ℝ} {G : LocalOp} {u : Waves area} {rev : Bool}
    {n : ℕ} {y : GlobalWave} (hr : 0 < r)
    (hy : reachable r k (panels h N) G u rev n y) :
    ∀ᵐ z ∂(volume : Measure ℂ), y z ≠ 0 → z ∈ port h 0 := by
  have h₀ : 0 < 2^r := by positivity
  have h₁ : 1 < 2^r := one_lt_pow₀ (by decide : (1:ℕ) < 2) hr.ne'
  unfold reachable at hy
  cases hy with
  | initial => exact incoming_port h N _ h₀
  | stay hstay => exact incoming_port h N _ h₀
  | @jump n y _ =>
    let f := if rev then traceAt r (panels h N) G 1 y 0 else traceAt r (panels h N) G 0 y 1
    have hf : ∀ᵐ z ∂(volume : Measure ℂ), f z ≠ 0 → z ∈ port h 0 := by
      cases rev with
      | false => exact incoming_port h N _ h₁
      | true => exact incoming_port h N _ h₀
    filter_upwards [hf,Lp.coeFn_smul (clock r k)⁻¹ f] with z hz hs
    intro hn
    apply hz
    intro he
    apply hn
    change ((clock r k)⁻¹ • f : GlobalWave) z = 0
    rw [hs,Pi.smul_apply,he,smul_zero]

theorem reset (y : GlobalWave)
    (hy : ∀ᵐ z ∂(volume : Measure ℂ), y z ≠ 0 → z ∈ port h 0) :
    ∀ f : GlobalWave, ∀ᵐ z ∂(volume : Measure ℂ), y z ≠ 0 → f z = rectOp h f z := by
  intro f
  filter_upwards [hy,rect_ae h f] with z hz hf
  intro hn
  exact ((show rectOp h f z = _ from hf).trans (Set.indicator_of_mem (hz hn) _)).symm

theorem restored (y : GlobalWave)
    (hy : ∀ᵐ z ∂(volume : Measure ℂ), y z ≠ 0 → z ∈ port h 0) :
    zeroExtend (liftPatch (spacing r) 0 y) = y := by
  apply ext_unique
  · apply Lp.ext
    filter_upwards [cut_disk_ae y,lift_ae (spacing r) 0 y] with z hz hv
    exact hz.trans hv.symm
  filter_upwards [hy] with z hz
  intro hn
  by_contra he
  apply hn
  have hh := compact_axis h (tube_plateau h (port_tube h (by positivity : 0 < 2^r) (hz he)))
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
