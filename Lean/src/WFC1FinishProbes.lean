import WFC1FinishDecay
import HourCRealization

/-! Fourier probes determine a bounded disk operator. This supplies
the spatial support of an arbitrary order-zero family from its symbol
without adding an operator-level support hypothesis. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol

variable {J : ℕ} {M : Model ℂ} {s : ℝ} {w : Window J} {f : Full}
  {T : P1Off.Op X} {D : Set ℂ}

theorem probes_determine (hs : 0 < s) {A B : DiskOp}
    (h : ∀ ξ, A (probeInput s ξ) = B (probeInput s ξ)) : A = B := by
  have he (v : X) : (A†) v - (B†) v = 0 := by
    let u := (A†) v - (B†) v
    have hp (ξ : ℂ) : Cone.sample 1 s ξ u = 0 := by
      change inner ℂ (probeInput s ξ) ((A†) v-(B†) v) = 0
      rw [inner_sub_right,adjoint_inner_right,adjoint_inner_right,h,sub_self]
    have hm := (RigidStrip.sample_mass hs u).2
    have hz : power 1 s u = fun _ => 0 := by
      funext ξ
      simp [power,hp]
    rw [hz,integral_zero] at hm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hm.symm).resolve_left (by positivity)))
  have hh : A† = B† := ContinuousLinearMap.ext (fun v => sub_eq_zero.mp (he v))
  rw [← adjoint_adjoint A,← adjoint_adjoint B,hh]

def ProbeFormula (s : ℝ) (T : P1Off.Op X) (f : Full) :=
  ∀ ζ : ℂ, ∃ g : CompactTest, insertTest g = T (probeInput s ζ) ∧
    ∀ z, g.val z = carrier s z ζ * f (baseAt z ζ.re,ζ.im)

/-- Ordinary order zero at a single scale, in the left convention. -/
structure LeftAt (D : Set ℂ) (s : ℝ) (T : P1Off.Op X) (f : Full) : Prop where
  bounded : ∃ L : DiskOp, (L.restrictScalars ℝ).toLinearMap = T
  lives : Lives D f
  jets : FixedSize f
  reads : ProbeFormula s T f

theorem LeftAt.fixed_by (h : LeftAt D s T f) (hs : 0 < s)
    {φ : C(ℂ,ℝ)} (hφ : ∀ z ∈ D, φ z = 1) (u : X) :
    Cone.spatial φ (T u) = T u := by
  obtain ⟨⟨L,rfl⟩,hl,_,hp⟩ := h
  have he : (Cone.spatial φ).comp L = L := by
    apply probes_determine hs
    intro ξ
    obtain ⟨g,hg,hg'⟩ := hp ξ
    change insertTest g = L (probeInput s ξ) at hg
    rw [comp_apply,← hg]
    apply Lp.ext
    filter_upwards [pointwise_ae area (Cone.value φ) (insertTest g),
      embed_ae area (g.val.comp coordinates)] with x hx hy
    rw [Cone.spatial,hx]
    change (φ (coordinates x):ℂ) * insertTest g x = insertTest g x
    by_cases hz : coordinates x ∈ D
    · rw [hφ _ hz,Complex.ofReal_one,one_mul]
    have hz' : g.val (coordinates x) = 0 := by
      rw [hg',hl.2 _ (by rw [position_base];exact hz),mul_zero]
    change insertTest g x = g.val (coordinates x) at hy
    rw [hy,hz',mul_zero]
  exact congrArg (fun Q : DiskOp => Q u) he

theorem order_data {T : Operators J Directions X} (h : OrderZero M 0 T) :
    ∃ f : Window J → Full, FullSize 0 f ∧
      ∀ w, LeftAt (tsupport M.χ) w.k⁻¹ (T w) (f w) := by
  obtain ⟨hL,f,hf,hr,hs,hj⟩ := h
  exact ⟨f,hs,fun w => ⟨hL w,hf w,hj w,hr w⟩⟩

theorem order_of_data {T : Operators J Directions X} {f : Window J → Full}
    (hf : FullSize 0 f) (h : ∀ w, LeftAt (tsupport M.χ) w.k⁻¹ (T w) (f w)) :
    OrderZero M 0 T :=
  ⟨fun w => (h w).bounded,f,fun w => (h w).lives,fun w => (h w).reads,hf,fun w => (h w).jets⟩

#print axioms probes_determine
#print axioms LeftAt.fixed_by
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
