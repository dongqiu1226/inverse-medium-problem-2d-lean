import HourCGreen
import HourFKinetic

/-!
Compact test functions on the actual disk, their injection in L² and
the algebraic realization of the spatial operators hD_e. All derivative
rules are proved on the compact test domain.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open RigidStrip (diff diff_mul diff_add diff_smooth lap_sides)

theorem inject_test : Function.Injective insertTest := by
  intro f g h
  have he : ∀ᵐ z ∂Measure.map coordinates area, f.val z = g.val z := by
    rw [coord_embed.measurableEmbedding.ae_map_iff]
    change embed area (f.val.comp coordinates) = embed area (g.val.comp coordinates) at h
    have hf := embed_ae area (f.val.comp coordinates)
    rw [h] at hf
    exact hf.symm.trans (embed_ae area (g.val.comp coordinates))
  rw [coord_area,ae_restrict_iff' measurableSet_closedBall] at he
  have hh : (f.val : ℂ → ℂ) =ᵐ[volume] (g.val : ℂ → ℂ) := by
    filter_upwards [he] with z hz
    by_cases h : z ∈ Metric.closedBall (0:ℂ) 4
    · exact hz h
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at h
    rw [f.property.2 z h,g.property.2 z h]
  apply Subtype.ext
  apply ContinuousMap.ext
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℂ)
    f.val.continuous g.val.continuous).mp hh)

def nilTest : CompactTest := ⟨0,contDiff_const,fun _ _ => rfl⟩

def sumTest (f g : CompactTest) : CompactTest :=
  ⟨f.val+g.val,f.property.1.add g.property.1,fun z hz => by
    rw [ContinuousMap.add_apply,f.property.2 _ hz,g.property.2 _ hz,add_zero]⟩

def scaleTest (b : ℂ) (f : CompactTest) : CompactTest :=
  ⟨b • f.val,contDiff_const.mul f.property.1,fun z hz => by
    change b * f.val z = _
    rw [f.property.2 _ hz,mul_zero]⟩

theorem insert_nil : insertTest nilTest = 0 := map_zero (embed area)

theorem insert_sum (f g : CompactTest) :
    insertTest (sumTest f g) = insertTest f + insertTest g :=
  map_add (embed area) (f.val.comp coordinates) (g.val.comp coordinates)

theorem insert_scale (b : ℂ) (f : CompactTest) :
    insertTest (scaleTest b f) = b • insertTest f :=
  map_smul (embed area) b (f.val.comp coordinates)

def tests : Submodule ℝ X where
  carrier := Set.range insertTest
  zero_mem' := ⟨nilTest,insert_nil⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨sumTest f g,insert_sum f g⟩
  smul_mem' := by
    rintro b _ ⟨f,rfl⟩
    exact ⟨scaleTest (b:ℂ) f,(insert_scale _ _).trans (Complex.coe_smul _ _)⟩

theorem diff_scalar (e b : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    diff e (fun z => b*f z) = fun z => b*diff e f z := by
  change diff e ((fun _ : ℂ => b) * f) = _
  rw [diff_mul e contDiff_const hf]
  funext z
  simp only [Pi.add_apply,Pi.mul_apply,diff,fderiv_const_apply,ContinuousLinearMap.zero_apply,
    zero_mul,zero_add]

def derivativeTest (h : ℝ) (e : ℂ) (f : CompactTest) : CompactTest :=
  let c := -Complex.I*(h:ℂ)
  let g := fun z => c*diff e f.val z
  have hs : ContDiff ℝ ∞ g := contDiff_const.mul (diff_smooth e f.property.1)
  ⟨⟨g,hs.continuous⟩,hs,by
    intro z hz
    have he : (f.val : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hz)] with y hy
      exact f.property.2 _ hy
    change c*(fderiv ℝ f.val z e) = 0
    rw [he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply,mul_zero]⟩

variable (h : ℝ) (e : ℂ)

theorem derivative_sum (f g : CompactTest) :
    derivativeTest h e (sumTest f g) = sumTest (derivativeTest h e f) (derivativeTest h e g) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  change (-Complex.I*(h:ℂ)) * diff e ((f.val : ℂ → ℂ)+(g.val : ℂ → ℂ)) z = _
  rw [diff_add e f.property.1 g.property.1,Pi.add_apply,mul_add]
  rfl

theorem derivative_scale (b : ℂ) (f : CompactTest) :
    derivativeTest h e (scaleTest b f) = scaleTest b (derivativeTest h e f) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  change (-Complex.I*(h:ℂ)) * diff e (fun z => b * f.val z) z =
    b*((-Complex.I*(h:ℂ)) * diff e f.val z)
  rw [diff_scalar e b f.property.1,mul_left_comm]

def derivativeGraph (v w : X) : Prop :=
  ∃ f : CompactTest, insertTest f = v ∧ insertTest (derivativeTest h e f) = w

theorem derivative_exists : ∃ T : P1Off.Op X,
    ∀ v w, derivativeGraph h e v w → T v = w := by
  apply graph_extension
  · refine ⟨scaleTest 0 nilTest,?_,?_⟩
    · rw [insert_scale,zero_smul]
    rw [derivative_scale,insert_scale,zero_smul]
  · rintro _ _ _ _ ⟨f,rfl,rfl⟩ ⟨g,rfl,rfl⟩
    exact ⟨sumTest f g,insert_sum f g,by rw [derivative_sum,insert_sum]⟩
  · rintro b _ _ ⟨f,rfl,rfl⟩
    have hscale (v : X) : (b:ℂ) • v = b • v := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (b:ℂ) v, Lp.coeFn_smul b v] with z hc hr
      rw [hc,hr,Pi.smul_apply,Pi.smul_apply,Complex.coe_smul]
    exact ⟨scaleTest (b:ℂ) f,by rw [insert_scale,hscale],
      by rw [derivative_scale,insert_scale,hscale]⟩
  · rintro _ _ _ ⟨f,rfl,rfl⟩ ⟨g,hg,rfl⟩
    rw [inject_test hg]

def derivOp : P1Off.Op X := Classical.choose (derivative_exists h e)

theorem deriv_op (f : CompactTest) :
    derivOp h e (insertTest f) = insertTest (derivativeTest h e f) :=
  Classical.choose_spec (derivative_exists h e) _ _ ⟨f,rfl,rfl⟩

theorem deriv_closed (u : X) (hu : u ∈ tests) : derivOp h e u ∈ tests := by
  obtain ⟨f,rfl⟩ := hu
  exact ⟨_,(deriv_op h e f).symm⟩

#print axioms inject_test
#print axioms derivative_exists
#print axioms deriv_op
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
