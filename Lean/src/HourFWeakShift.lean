import HourFEnergy

/-! Transform tests under the affine change of coordinates. The
coefficient is *not* invariant on the full disk. The corrected source
contains the actual potential at the target. It agrees with the
translated old source precisely on the comparison region. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

variable {r p j b : ℕ} {h : LensData r p} {φ : C(ℂ,ℝ)} {N k : ℕ → ℝ}

abbrev restrictPlane (f : C(ℂ,ℂ)) := embed area (f.comp coordinates)

theorem whole_test (f : C(ℂ,ℂ)) (u : Waves area) :
    inner ℂ (restrictPlane f) u = ∫ z, inner ℂ (f z) (extendDisk u z) := by
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4, inner ℂ (f z) (extendDisk u z) = 0 := by
    intro z hz
    simp [extendDisk,hz]
  rw [restrictPlane,L2.inner_def,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← coord_area,coord_embed.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards [embed_ae area (f.comp coordinates)] with x hx
  rw [hx,ContinuousMap.comp_apply,extend_at]

def moveTest (r j b : ℕ) (f : C(ℂ,ℂ)) : C(ℂ,ℂ) :=
  ⟨f ∘ shift r b j,f.continuous.comp (shift_smooth _ _ _).continuous⟩

theorem move_inner (r j b : ℕ) (f : C(ℂ,ℂ)) (hf : ∀ z, 4 < ‖z‖ → f z = 0)
    (u : Waves area) :
    inner ℂ (restrictPlane f) (aligned (spacing r) j b u) =
      inner ℂ (restrictPlane (moveTest r j b f)) u := by
  rw [whole_test (moveTest r j b f),← shift_integral r j b]
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4,
      inner ℂ (moveTest r j b f (shift r j b z)) (extendDisk u (shift r j b z)) = 0 := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hz
    simp [moveTest,shift_cancel',hf _ hz]
  rw [restrictPlane,L2.inner_def,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← coord_area,coord_embed.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards [embed_ae area (f.comp coordinates),
    lift_rep (spacing r) b (local_ae (spacing r) j u)] with x hx he
  rw [hx,aligned,he]
  simp only [moveTest,ContinuousMap.coe_mk,ContinuousMap.comp_apply,Function.comp_apply,
    shift_cancel']
  rfl

def shiftedTest (r j b : ℕ) (f : CompactTest) : SmoothPlane :=
  ⟨moveTest r j b f.val,f.property.1.comp (shift_smooth _ _ _)⟩

theorem free_inner (r j b : ℕ) (f : CompactTest) (s : ℝ) (u : Waves area) :
    inner ℂ (freeDifferential s f) (aligned (spacing r) j b u) =
      inner ℂ (freeTrace s (shiftedTest r j b f)) u := by
  let a : C(ℂ,ℂ) := ⟨kinetic s f.val,kinetic_cont s f⟩
  have he : moveTest r j b a = freeSmooth s (shiftedTest r j b f) := by
    apply ContinuousMap.ext
    exact congrFun (kinetic_shift r b j f.property.1 s).symm
  exact (move_inner r j b a (fun z hz => kinetic_zero s f hz) u).trans
    (by rw [he])

def residual (M : Model ℂ) (r j b : ℕ) (v w : Waves area) :=
  aligned (spacing r) j b w - baseOp area coordinates M (aligned (spacing r) j b v)

theorem weak_shift (M : Model ℂ) (r j b : ℕ) {s : ℝ} {v w : Waves area}
    (hw : ∀ f : SmoothPlane, inner ℂ (freeTrace s f) v = inner ℂ (projectSmooth f) w) :
    Weak insertTest (freeDifferential s) (baseOp area coordinates M)
      (aligned (spacing r) j b v) (residual M r j b v w) := by
  intro f
  rw [differential,inner_sub_left,← adjoint_inner_right,self_base,free_inner,hw,
    residual,inner_sub_right,insertTest]
  exact congrArg (fun z => z - inner ℂ (restrictPlane f.val)
    (baseOp area coordinates M (aligned (spacing r) j b v)))
      (move_inner r j b f.val f.property.2 w).symm

theorem residual_bound (M : Model ℂ) (r j b : ℕ) (d : Mesh N k)
    {v w : ℕ → Waves area} (hv : Moderate (scale k) v) (hw : Moderate (scale k) w) :
    Moderate (scale k) (fun m => residual M r j b (v m) (w m)) :=
  (mod_align r j b hw).sub (mod_op d.pos (mod_align r j b hv) (baseOp area coordinates M))
    d.pos d.upper

theorem move_ae (r j b : ℕ) (P : ℂ → Prop)
    (hP : ∀ᵐ x ∂area, P (coordinates x)) :
    ∀ᵐ x ∂area, shift r j b (coordinates x) ∈ Metric.closedBall (0:ℂ) 4 →
      P (shift r j b (coordinates x)) := by
  have hp : ∀ᵐ z ∂Measure.map coordinates area, P z := by
    rw [coord_embed.measurableEmbedding.ae_map_iff]
    exact hP
  rw [coord_area,ae_restrict_iff' measurableSet_closedBall] at hp
  have hq : ∀ᵐ z ∂Measure.map (shift r j b) volume, z ∈ Metric.closedBall (0:ℂ) 4 → P z := by
    rw [(shift_area r j b).map_eq]
    exact hp
  have hr : ∀ᵐ z ∂Measure.map coordinates area,
      shift r j b z ∈ Metric.closedBall (0:ℂ) 4 → P (shift r j b z) := by
    rw [coord_area]
    exact ae_restrict_of_ae (ae_of_ae_map (shift_area r j b).measurable.aemeasurable hq)
  exact ae_of_ae_map coordinates.continuous.aemeasurable hr

theorem derivatives_zero_on {D : Set ℂ} (ho : IsOpen D) (hs : ContDiff ℝ ∞ φ) (hone : ∀ z, z ∈ D → φ z = 1)
    {z : ℂ} (hz : z ∈ D) :
    derivCut φ hs 1 z = 0 ∧ derivCut φ hs Complex.I z = 0 ∧ lapCut φ hs z = 0 := by
  have hd (e : ℂ) (x : ℂ) (hx : x ∈ D) : derivCut φ hs e x = 0 := by
    have he : (φ : ℂ → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact hone _ hy
    change fderiv ℝ φ x e = 0
    rw [he.fderiv_eq,fderiv_const_apply,zero_apply]
  have hd' (e : ℂ) : derivCut (derivCut φ hs e) (dcut_smooth hs e) e z = 0 := by
    have he : (derivCut φ hs e : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hz] with y hy
      exact hd e _ hy
    change fderiv ℝ (derivCut φ hs e) z e = 0
    rw [he.fderiv_eq,fderiv_const_apply,zero_apply]
  exact ⟨hd 1 z hz,hd Complex.I z hz,by rw [lapCut,ContinuousMap.add_apply,hd',hd',zero_add]⟩

set_option maxHeartbeats 1500000 in
theorem forcing_on {Ω : Set ℂ} (ho : IsOpen Ω) (M : Model ℂ) (s : ℝ) (hs : ContDiff ℝ ∞ φ)
    (hone : ∀ z, z ∈ Ω → φ z = 1) (u g a b : Waves area) :
    ∀ᵐ x ∂area, coordinates x ∈ Ω →
      spatial φ u x = u x ∧ forcing M s hs u g a b x =
        g x + (M.r (coordinates x):ℂ) * u x := by
  let v := baseOp area coordinates M u
  let d₁ := spatial (derivCut φ hs 1) a
  let d₂ := spatial (derivCut φ hs Complex.I) b
  let e := spatial (lapCut φ hs) u
  let G := spatial φ (g+v)
  let D := e + (2:ℂ) • (d₁+d₂)
  filter_upwards [pointwise_ae area (value φ) u,pointwise_ae area (value φ) (g+v),
    Lp.coeFn_add g v,pointwise_ae area (baseValue coordinates M) u,
    pointwise_ae area (value (derivCut φ hs 1)) a,
    pointwise_ae area (value (derivCut φ hs Complex.I)) b,
    pointwise_ae area (value (lapCut φ hs)) u,Lp.coeFn_add d₁ d₂,
    Lp.coeFn_smul (2:ℂ) (d₁+d₂),Lp.coeFn_add e ((2:ℂ) • (d₁+d₂)),
    Lp.coeFn_smul ((s^2:ℝ):ℂ) D,Lp.coeFn_sub G (((s^2:ℝ):ℂ) • D)] with
      x hx hG hv hV h₁ h₂ he hd h₂d hD hsD hf
  intro hz
  obtain ⟨h₁',h₂',he'⟩ := derivatives_zero_on ho hs hone hz
  have hu' : value φ x = 1 := by simp [value,hone _ hz]
  have ha : d₁ x = 0 := by simpa [d₁,spatial,value,h₁'] using h₁
  have hb : d₂ x = 0 := by simpa [d₂,spatial,value,h₂'] using h₂
  have hc : e x = 0 := by simpa [e,spatial,value,he'] using he
  have hzero : D x = 0 := by
    unfold D
    rw [hD,Pi.add_apply,h₂d,Pi.smul_apply,hd,Pi.add_apply,ha,hb,hc,add_zero,smul_zero,add_zero]
  change pointwise area (value φ) u x = _ ∧ (G - ((s^2:ℝ):ℂ) • D) x = _
  rw [hx,hu',one_mul,hf,Pi.sub_apply,hsD,Pi.smul_apply,hzero,smul_zero,sub_zero]
  unfold G spatial
  rw [hG,hu',one_mul,hv,Pi.add_apply]
  unfold v baseOp
  rw [hV]
  exact ⟨rfl,rfl⟩

theorem local_forcing (M : Model ℂ) (s : ℝ) (hs : ContDiff ℝ ∞ φ)
    (hone : ∀ z, ‖z‖ ≤ 1 → φ z = 1) (u g a b : Waves area) :
    ∀ᵐ x ∂area, ‖coordinates x‖ < 1 →
      spatial φ u x = u x ∧ forcing M s hs u g a b x =
        g x + (M.r (coordinates x):ℂ) * u x := by
  exact forcing_on (isOpen_lt continuous_norm continuous_const) M s hs
    (Ω:={z : ℂ | ‖z‖ < 1}) (fun z hz => hone z (le_of_lt hz)) u g a b

theorem local_shift (hj : j < 2^r) (hb : b < 2^r)
    {u g v w : Waves area}
    (he : ∀ᵐ x ∂area, ‖coordinates x‖ < 1 →
      v x = u x ∧ w x = g x + ((medium h).r (coordinates x):ℂ) * u x) :
    ∀ᵐ x ∂area, tube h (coordinates x) →
      aligned (spacing r) j b v x = aligned (spacing r) j b u x ∧
      residual (medium h) r j b v w x = aligned (spacing r) j b g x := by
  let L := spacing r
  let U := aligned L j b v
  let V := baseOp area coordinates (medium h) U
  let P := fun z : ℂ => ‖z‖ < 1 → extendDisk v z = extendDisk u z ∧
    extendDisk w z = extendDisk g z + ((medium h).r z:ℂ) * extendDisk u z
  have hp : ∀ᵐ x ∂area, P (coordinates x) := by
    simp only [P,extend_at]
    exact he
  have ha (a : Waves area) : ∀ᵐ x ∂area,
      aligned L j b a x = extendDisk a (shift r j b (coordinates x)) :=
    lift_rep L b (local_ae L j a)
  filter_upwards [move_ae r j b P hp,ha v,ha u,ha w,ha g,Lp.coeFn_sub (aligned L j b w) V,
    pointwise_ae area (baseValue coordinates (medium h)) U] with x hx hv hu hw hg hs hV
  intro hz
  have hh := compact_axis h (shift_plateau h hj hb hz)
  obtain ⟨hv',hw'⟩ := hx (by rw [Metric.mem_closedBall,dist_zero_right];linarith)
    (by linarith)
  change U x = aligned L j b u x ∧ (aligned L j b w - V) x = aligned L j b g x
  have hV' : V x = ((medium h).r (coordinates x):ℂ) * U x := hV
  have hU : U x = extendDisk v (shift r j b (coordinates x)) := hv
  rw [hs,Pi.sub_apply,hV',hU,hu,hw,hg,hv',hw',shift_medium h hj hb hz,add_sub_cancel_right]
  exact ⟨rfl,rfl⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
