import HourFCorrection

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Derive the low-pass approximation from weak local regularity,
ordinary Weyl calculus, and the energy iteration. This removes a
separate high-frequency estimate from the detector assumptions. -/

variable {r p : ℕ} {h : LensData r p} {F : ℝ → DiskOp}
    {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)} {B : ℂ → ℂ}
    {N k : ℕ → ℝ} {u : ℕ → Waves area} {U G : Set ℂ} {φ : C(ℂ,ℝ)}

theorem weak_shift_free (M : Model ℂ) {s : ℝ} {v w : Waves area}
    (hw : ∀ f : SmoothPlane, inner ℂ (freeTrace s f) v = inner ℂ (projectSmooth f) w) :
    Weak insertTest (freeDifferential s) (baseOp area coordinates M)
      v (w - baseOp area coordinates M v) := by
  intro f
  rw [differential,inner_sub_left,← adjoint_inner_right,self_base,inner_sub_right]
  exact congrArg (fun z => z - inner ℂ (insertTest f) (baseOp area coordinates M v))
    (hw ⟨f.val,f.property.1⟩)

theorem local_cut (o : Optics F A lee B) (d : Mesh N k)
    (hu : Quasimode (medium h) U (scale k) u)
    (ho : IsOpen U) (hs : ContDiff ℝ ∞ φ)
    (hc : tsupport φ ⊆ Metric.closedBall (0:ℂ) 2)
    (he : ∀ z ∈ U, φ z = 1) :
    Quasimode (medium h) U (scale k) (fun n => spatial φ (u n)) := by
  obtain ⟨hm,g,hg,hr,hw⟩ := hu
  choose a b ha hb using fun n => o.interior (medium h) (scale k n) (d.pos n) (u n) (g n)
    (hw n) interior Metric.isOpen_ball interior_small
  have hi : tsupport φ ⊆ interior := hc.trans
    (Metric.closedBall_subset_ball (by norm_num : (2:ℝ)<3))
  let w := fun n => forcing (medium h) (scale k n) hs (u n) (g n) (a n) (b n)
  let V := baseOp area coordinates (medium h)
  have hw' : Moderate (scale k) w :=
    forcing_growth _ (disk_margin h).1 o.green d hm hg hw ha hb hs hc
  have hv := mod_op d.pos hm (spatial φ)
  refine ⟨hv,fun n => w n - V (spatial φ (u n)),
    hw'.sub (mod_op d.pos hv V) d.pos d.upper,?_,
    fun n => weak_shift_free _ (weak_cut _ (hw n) (ha n) (hb n) hs hi)⟩
  intro ψ hψ hψ' ht
  have hh (n : ℕ) : spatial ψ (w n - V (spatial φ (u n))) = spatial ψ (g n) := by
    apply spatial_eq ht
    filter_upwards [forcing_on ho (medium h) (scale k n) hs he (u n) (g n) (a n) (b n),
      pointwise_ae area (baseValue coordinates (medium h)) (spatial φ (u n)),
      Lp.coeFn_sub (w n) (V (spatial φ (u n)))] with x hx hv' hw''
    intro hz
    obtain ⟨h₁,h₂⟩ := hx hz
    have hV : V (spatial φ (u n)) x =
        ((medium h).r (coordinates x):ℂ)*spatial φ (u n) x := hv'
    rw [hw'',Pi.sub_apply,hV,h₁]
    exact (congrArg (fun y => y - ((medium h).r (coordinates x):ℂ)*u n x) h₂).trans
      (add_sub_cancel_right _ _)
  simp_rw [hh]
  exact hr _ hψ hψ' ht

def diskCap : ContDiffBump (0:ℂ) := ⟨4,5,by norm_num,by norm_num⟩

def flatBand : Slice ℂ := fun y => diskCap y.1 * momCap y.2

theorem flat_smooth : ContDiff ℝ ∞ flatBand :=
  (diskCap.contDiff.comp contDiff_fst).mul (momCap.contDiff.comp contDiff_snd)

theorem flat_compact : HasCompactSupport flatBand := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:ℂ) 5).prod (isCompact_closedBall (0:ℂ) 2))
  intro y hy
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (show diskCap y.1 * momCap y.2 ≠ 0 from hy)
  change dist y.1 0 ≤ 5 ∧ dist y.2 0 ≤ 2
  exact ⟨le_of_not_gt fun h => h₁ (diskCap.zero_of_le_dist h.le),
    le_of_not_gt fun h => h₂ (momCap.zero_of_le_dist h.le)⟩

theorem flat_one {x : ℂ × ℂ} (hx : ‖x.1‖ < 4) (hξ : ‖x.2‖ ≤ 1) :
    ∀ᶠ y in 𝓝 x, flatBand y = 1 := by
  filter_upwards [continuous_fst.norm.continuousAt.eventually (Iio_mem_nhds hx),
    continuous_snd.norm.continuousAt.eventually
      (Iio_mem_nhds (by linarith : ‖x.2‖ < 3/2))] with y hy hy'
  have h₁ : ‖y.1‖ < 4 := hy
  have h₂ : ‖y.2‖ < 3/2 := hy'
  rw [flatBand,diskCap.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right];exact h₁.le),momCap.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right];exact h₂.le),one_mul]

theorem flat_brackets {x : ℂ × ℂ} {M : Model ℂ} (hx : ∀ᶠ y in 𝓝 x, flatBand y = 1) :
    ZeroBrackets M flatBand x := by
  have h₁ : (fun z => flatBand (z,x.2)) =ᶠ[𝓝 x.1] fun _ => 1 :=
    (show Tendsto (fun z : ℂ => (z,x.2)) (𝓝 x.1) (𝓝 x) from
      tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hx
  have h₂ : (fun ξ => flatBand (x.1,ξ)) =ᶠ[𝓝 x.2] fun _ => 1 :=
    (show Tendsto (fun ξ : ℂ => (x.1,ξ)) (𝓝 x.2) (𝓝 x) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hx
  constructor
  · intro i
    rw [partial_congr _ h₁]
    simp [partials]
  intro is hn
  rw [partial_congr _ h₂]
  cases is with
  | nil => exact (hn rfl).elim
  | cons i is =>
    have hI : Invariant (fun _ => 1) i := fun _ _ => rfl
    rw [hI.vanish (is:=i::is) (by simp),Pi.zero_apply,mul_zero]

theorem symbol_bound (o : Optics F A lee B) (d : Mesh N k) (hu : Moderate (scale k) u)
    {q : Slice ℂ} (hs : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    Moderate (scale k) (applySymbol A (scale k) q u) := by
  obtain ⟨j,C,hC,h₁⟩ := hu
  obtain ⟨D,hD⟩ := o.zero _ d.pos d.zero (fun _ => q) (fixed hs hc)
  refine ⟨j,|D| * C,by positivity,?_⟩
  filter_upwards [h₁,hD] with n hn hn'
  rw [mul_assoc]
  exact ((realOp A (scale k n) q).le_opNorm _).trans
    (mul_le_mul (hn'.trans (le_abs_self _)) hn (norm_nonneg _) (abs_nonneg _))

theorem lowpass (o : Optics F A lee B) (W : WeylLocal A) (d : Mesh N k)
    (hu : Quasimode (medium h) U (scale k) u) (ho : IsOpen U)
    (hc : closure U ⊆ Metric.ball (0:ℂ) 4)
    (hw : ∀ y ∈ WF A (scale k) u, y.1 ∈ U → ‖y.2‖ ≤ 1) :
    RapidOn U (scale k) (fun n => u n - applySymbol A (scale k) flatBand u n) := by
  have h₄ {z : ℂ} (hz : z ∈ U) : ‖z‖ < 4 := by
    simpa [Metric.mem_ball] using hc (subset_closure hz)
  have hV : Quasimode (medium h) U (scale k) (applySymbol A (scale k) flatBand u) := by
    refine ⟨symbol_bound o d hu.1 flat_smooth flat_compact,
      W.zero_expansion _ U (disk_margin h).1 ho hc _ d.pos d.anti d.zero u hu _
        flat_smooth flat_compact ?_⟩
    intro y hy hy'
    exact (eventually_eventually_nhds.mpr
      (flat_one (h₄ hy) (characteristic_size hy'))).mono fun _ h' => flat_brackets h'
  apply rapid_quasimode o d (hu.sub hV d) ho hc
  intro y hy hz
  have hn := wf_sub d.pos d.upper d.anti d.zero o.loc hu.1 hV.1 (h₄ hz) hy
  have hmem := hn.elim id (fun hh =>
    (o.pseudo _ d.pos d.anti d.zero u hu.1 _ flat_smooth flat_compact y hh (h₄ hz)).1)
  exact W.complement _ d.pos d.anti d.zero u hu.1 _ flat_smooth flat_compact y (h₄ hz)
    (flat_one (h₄ hz) (hw y hmem hz)) hy

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
