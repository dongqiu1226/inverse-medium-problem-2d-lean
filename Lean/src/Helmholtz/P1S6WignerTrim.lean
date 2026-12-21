import Helmholtz.P1S6Laplacian
import Helmholtz.P1S6WeakAction

/-! Lemma 6.3, lines 2513–2555. Class C. Localization to compact smooth tests. The differential operator is unchanged on the disk whenever the localized and original representatives agree in L². -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open Filter TestSpace InnerProductSpace Laplacian
def interiorProfile : ContDiffBump (0:ℂ) := ⟨7/2,15/4,by norm_num,by norm_num⟩

def trim : C(ℂ,ℂ) :=
  ⟨fun z => (interiorProfile z : ℂ),Complex.continuous_ofReal.comp interiorProfile.continuous⟩

theorem trim_smooth : ContDiff ℝ ∞ trim :=
  Complex.ofRealCLM.contDiff.comp interiorProfile.contDiff

def exteriorTest (f : CompactTest) : CompactTest :=
  ⟨f.val - trim * f.val,f.property.1.sub (trim_smooth.mul f.property.1),
    fun z hz => by simp [f.property.2 z hz]⟩

theorem exterior_zero (f : CompactTest) (z : ℂ) (hz : ‖z‖ ≤ 7/2) :
    (exteriorTest f).val z = 0 := by
  have hs : trim z = 1 := by
    change (interiorProfile z : ℂ) = 1
    rw [interiorProfile.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right];exact hz),
      Complex.ofReal_one]
  change f.val z - trim z * f.val z = 0
  rw [hs,one_mul,sub_self]

def trimOp := pointwise area (trim.comp coordinates)

theorem trim_fix {v : Waves area}
    (h : ∀ f, inner ℂ (insertTest (exteriorTest f)) v = 0) : trimOp v = v := by
  have hs : trimOp† = trimOp := pointwise_symm area _ (fun _ => Complex.conj_ofReal _)
  apply test_eq test_dense
  intro f
  have he : insertTest (exteriorTest f) = insertTest f - trimOp (insertTest f) := by
    unfold insertTest trimOp
    rw [pointwise_embed,← map_sub]
    rfl
  have hz := h f
  rw [he,inner_sub_left,← adjoint_inner_right,hs,sub_eq_zero] at hz
  exact hz.symm

def sample (g : C(ℂ,ℂ)) := embed area (g.comp coordinates)

def trimmed (g : SmoothPlane) : CompactTest :=
  ⟨trim*g.val,trim_smooth.mul g.property,fun z hz => by
    have he : trim z = 0 := by
      change (interiorProfile z : ℂ) = 0
      rw [interiorProfile.zero_of_le_dist (by rw [dist_zero_right];change 15/4 ≤ ‖z‖;linarith),
        Complex.ofReal_zero]
    simp [he]⟩

theorem insert_trimmed (g : SmoothPlane) : insertTest (trimmed g) = trimOp (sample g.val) := by
  rw [trimOp,sample,pointwise_embed]
  rfl

theorem disk_agreement (g f : C(ℂ,ℂ)) (h : sample g = sample f) :
    EqOn g f (Metric.ball (0:ℂ) 4) := by
  have he : (g : ℂ → ℂ) =ᵐ[Measure.map coordinates area] f := by
    change ∀ᵐ z ∂Measure.map coordinates area, g z = f z
    rw [coord_embed.measurableEmbedding.ae_map_iff]
    have hg := embed_ae area (g.comp coordinates)
    have hf := embed_ae area (f.comp coordinates)
    unfold sample at h
    rw [h] at hg
    exact hg.symm.trans hf
  rw [coord_area] at he
  exact Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall he)
    Metric.isOpen_ball g.continuous.continuousOn f.continuous.continuousOn

theorem kinetic_agreement (t : ℝ) (g f : C(ℂ,ℂ)) (h : sample g = sample f) :
    ∀ᵐ y ∂area, kinetic t g (coordinates y) = kinetic t f (coordinates y) := by
  filter_upwards [positive_collar] with y hy
  have hz : coordinates y ∈ Metric.ball (0:ℂ) 4 := by
    change coordinates y ∈ Metric.ball (0:ℂ) collar.rOut
    rw [← collar.support_eq]
    exact fun hx => hy (by change (collar (coordinates y) : ℂ) = 0;rw [hx,Complex.ofReal_zero])
  have he := (disk_agreement g f h).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)
  rw [kinetic,kinetic,he.eq_of_nhds,(laplacian_congr_nhds he).eq_of_nhds]

#print axioms trim_smooth
#print axioms exterior_zero
#print axioms trim_fix
#print axioms insert_trimmed
#print axioms disk_agreement
#print axioms kinetic_agreement
end Helmholtz.Instability.P1HS

