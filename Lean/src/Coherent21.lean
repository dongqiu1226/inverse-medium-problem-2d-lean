import DiskPacket21

/-! An explicit normalized test at an interior phase point. The modulation
is the one in the detector Fourier probe. The packet is chosen before
either symbol and before their masks. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {A : Op ℂ LocalOp} {x : PhasePt} {h : ℝ} {U : Set ℂ}
set_option maxHeartbeats 2600000

def bumpAt (z : ℂ) (r : ℝ) (hr : 0 < r) : ContDiffBump z :=
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

def windowAt (x : PhasePt) (h : ℝ) : C(ℂ,ℝ) :=
  if hh : 0 < h then
    ⟨bumpAt x.1 (Real.sqrt h) (Real.sqrt_pos.mpr hh), (bumpAt _ _ _).continuous⟩
  else 0

def rawTest (x : PhasePt) (h : ℝ) : Waves area :=
  embed area (probe (windowAt x h) h x.2)

def normalizedTest (x : PhasePt) (h : ℝ) : Waves area :=
  (‖rawTest x h‖⁻¹ : ℝ) • rawTest x h

theorem raw_nonzero (hh : 0 < h) (hs : Metric.ball x.1 (Real.sqrt h) ⊆ Metric.ball (0:ℂ) 4) :
    rawTest x h ≠ 0 := by
  intro hz
  let V := Metric.ball x.1 (Real.sqrt h/2)
  have hr := Real.sqrt_pos.mpr hh
  have hv : MeasurableSet V := measurableSet_ball
  have sub : V ⊆ Metric.closedBall (0:ℂ) 4 :=
    (Metric.ball_subset_ball (half_le_self hr.le)).trans (hs.trans Metric.ball_subset_closedBall)
  have pos : 0 < area (coordinates ⁻¹' V) := by
    rw [← Measure.map_apply coordinates.continuous.measurable hv,coord_area,
      Measure.restrict_apply hv,inter_eq_self_of_subset_left sub]
    exact Metric.isOpen_ball.measure_pos volume ⟨x.1,Metric.mem_ball_self (half_pos hr)⟩
  have he : ⇑(rawTest x h) =ᵐ[area] probe (windowAt x h) h x.2 := embed_ae area _
  rw [hz] at he
  have hn : ∀ᵐ z ∂area, z ∉ coordinates ⁻¹' V := by
    filter_upwards [he,Lp.coeFn_zero ℂ 2 area] with z he hz' hmem
    have one : windowAt x h (coordinates z) = 1 := by
      rw [windowAt,dif_pos hh]
      exact (bumpAt x.1 _ hr).one_of_mem_closedBall (Metric.ball_subset_closedBall hmem)
    have hz'' : probe (windowAt x h) h x.2 z = 0 := he.symm.trans hz'
    change (windowAt x h (coordinates z):ℂ) * Complex.exp _ = 0 at hz''
    rw [one,Complex.ofReal_one,one_mul] at hz''
    exact Complex.exp_ne_zero _ hz''
  exact pos.ne' (by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hn)

theorem packet_interior (hh : 0 < h) (hs : Metric.ball x.1 (Real.sqrt h) ⊆ U)
    (hd : U ⊆ Metric.ball (0:ℂ) 4) :
    ‖normalizedTest x h‖ = 1 ∧ (∀ᵐ z ∂area, coordinates z ∉ U → normalizedTest x h z = 0) := by
  constructor
  · have ne := norm_ne_zero_iff.mpr (raw_nonzero hh (hs.trans hd))
    rw [normalizedTest,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ ne]
  have he : ⇑(rawTest x h) =ᵐ[area] probe (windowAt x h) h x.2 := embed_ae area _
  unfold normalizedTest
  filter_upwards [Lp.coeFn_smul (‖rawTest x h‖⁻¹ : ℝ) (rawTest x h),he] with z e e' hz
  have outside : Real.sqrt h ≤ dist (coordinates z) x.1 :=
    le_of_not_gt (fun h => hz (hs h))
  have zero : windowAt x h (coordinates z) = 0 := by
    rw [windowAt,dif_pos hh]
    exact (bumpAt x.1 _ (Real.sqrt_pos.mpr hh)).zero_of_le_dist outside
  rw [e,Pi.smul_apply,e']
  simp [probe,zero]

/-- Standard coherent-state evaluation on a fixed interior disk. No
moving geometry, comparison operator, inverse chart or detector. -/
def CoherentEvaluation (A : Op ℂ LocalOp) :=
  ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
  ∀ x : PhasePt, ‖x.1‖ < 4 →
  ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball (0:ℂ) 4 →
  ∀ s : Sym, SymbolSequence (fun _ => 1) (fun n => (s n).1) →
    SymbolSequence (fun _ => 1) (fun n => (s n).2) →
    (∃ K : Set PhasePt, IsCompact K ∧ ∀ n z, z ∉ K → valueAt s n z = 0) →
    Tendsto (fun n => disk A t φ s n (normalizedTest x (t n)) -
      ((φ x.1:ℂ)^2 * valueAt s n x) • normalizedTest x (t n)) atTop (𝓝 0)

theorem evaluation_flat (e : CoherentEvaluation A) (hd : U ⊆ Metric.ball (0:ℂ) 4)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hz : Tendsto t atTop (𝓝 0))
    (hx : x.1 ∈ U) {φ : C(ℂ,ℝ)} {s : Sym} (hs : FlatSymbol U φ s) :
    Tendsto (fun n => disk A t φ s n (normalizedTest x (t n)) -
      valueAt s n x • normalizedTest x (t n)) atTop (𝓝 0) := by
  obtain ⟨hc,hc',hU,h₁,h₂,K,hK,one,van⟩ := hs
  have h := e t ht hz x (by simpa using hd hx) φ hc hc' (hU.trans hd) s h₁ h₂ ⟨K,hK,van⟩
  have eq (n) : (φ x.1:ℂ)^2 * valueAt s n x = valueAt s n x := by
    by_cases hk : x ∈ K
    · rw [(one x hk).self_of_nhds]; simp
    rw [van n x hk,mul_zero]
  simp_rw [eq] at h
  exact h

theorem packets (e : CoherentEvaluation A) : EuclideanPackets A := by
  intro U ho hd t ht hz φ ψ s r hs hr x hx δ hδ
  have h := (evaluation_flat e hd ht hz hx hs).sub (evaluation_flat e hd ht hz hx hr)
  rw [sub_zero] at h
  obtain ⟨ρ,hρ,sub⟩ := Metric.isOpen_iff.mp ho x.1 hx
  have lim : Tendsto (fun n => Real.sqrt (t n)) atTop (𝓝 0) := by
    simpa using hz.sqrt
  filter_upwards [lim.eventually (gt_mem_nhds hρ),h.eventually (Metric.ball_mem_nhds _ hδ)]
    with n hn hb
  obtain ⟨hu,he⟩ := packet_interior (ht n) ((Metric.ball_subset_ball hn.le).trans sub) hd
  refine ⟨normalizedTest x (t n),hu,he,?_⟩
  rw [sub_apply,sub_smul,sub_sub_sub_comm]
  exact (show ‖_‖ < δ by simpa only [Metric.mem_ball,dist_zero_right] using hb).le

#print axioms raw_nonzero
#print axioms packets
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
