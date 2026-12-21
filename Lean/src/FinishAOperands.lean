import FinishAUniform

/-! Normalizations of the left quantizer in Mathlib's Fourier
convention. Spatial-only cutoffs are handled separately and need
no momentum support. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open Helmholtz.P1S4Mode
open scoped ContDiff Real
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {h C R : ℝ} {N : ℕ} {a : Index → Pair → ℝ} {K : Set Index}
  {Q : Quantizer} {A : Collection}

def FourierActs (a : Symbol) (h : ℝ) (X : Op) :=
  ∀ f : State, ∀ᵐ x : Plane ∂volume,
    let g := fun ξ : Plane => mode x ξ * a (x,(2*π*h) • ξ) * (𝓕 f : State) ξ
    Integrable g ∧ X f x = ∫ ξ, g ξ

def SpatialActs (a : Symbol) (X : Op) :=
  (∀ z, a z = a (z.1,0)) ∧
    ∀ f : State, ∀ᵐ x : Plane ∂volume, X f x = a (x,0) * f x

structure Left (Q : Quantizer) : Prop where
  subtract : ∀ h > 0, ∀ a b, Q h (a-b) = Q h a-Q h b
  fourier : ∀ h > 0, ∀ a X, ContDiff ℝ ∞ a → HasCompactSupport a →
    FourierActs a h X → Q h a = X
  spatial : ∀ h > 0, ∀ a X, ContDiff ℝ ∞ a → SpatialActs a X → Q h a = X

theorem Left.one (p : Left Q) (hp : 0 < h) : Q h (fun _ => 1) = 1 := by
  apply p.spatial _ hp _ _ contDiff_const
  refine ⟨fun _ => rfl,fun f => Eventually.of_forall fun x => ?_⟩
  change f x = (1:ℂ) * f x
  exact (one_mul _).symm

theorem Left.test (p : Left Q) (hp : 0 < h) {f : Pair → ℝ} (hf : Limited R f) :
    Q h (fun z => (f z : ℂ)) = action h f := by
  apply p.fourier _ hp _ _ (Complex.ofRealCLM.contDiff.comp hf.smooth)
  · apply HasCompactSupport.of_support_subset_isCompact hf.pure.compact.isCompact
    intro z hz
    exact subset_tsupport _ (show f z ≠ 0 from fun he => hz (by simp [he]))
  exact hf.eval hp

theorem exactly (r : InRange h) {X : Op} {S : Set Pair} {f : Symbol}
    (n : ℕ) (hc : 0 ≤ C) (hS : IsClosed S) (hs : Tested h N C S f)
    (he : Q h f = X) : Approx Q h n N C S X := by
  refine ⟨hS,f,hs,?_⟩
  rw [he,sub_self,norm_zero]
  exact mul_nonneg hc (r.step n).1

theorem constant_jets (j : ℕ) (z : Pair) :
    ‖iteratedFDeriv ℝ j (fun _ : Pair => (1:ℂ)) z‖ ≤ 1 := by
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero,norm_one]
  | succ j => rw [iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,norm_zero];exact zero_le_one

theorem unital (g : Composition Q) (p : Left Q) : Expands Q Unital := by
  apply expands g
  intro n N
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_range] with h r X S hs
  obtain ⟨rfl,rfl⟩ := hs
  exact exactly r n zero_le_one isClosed_univ
    ⟨contDiff_const,subset_univ _,fun j _ => constant_jets j⟩ (p.one r.1)

def realSymbol (f : Pair → ℝ) : Symbol := fun z => (f z:ℂ)

theorem fixed_jet {f : Pair → ℝ} (hf : ContDiff ℝ ∞ f) (hj : FixedJets N C f)
    (r : InRange h) (j : ℕ) (hu : j ≤ N) (z : Pair) :
    ‖iteratedFDeriv ℝ j (realSymbol f ∘ scalePhase h) z‖ ≤ ‖Complex.ofRealCLM‖*C := by
  have hs := Complex.ofRealCLM.contDiff.comp hf
  apply (r.contract hs j z).trans
  exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (hf.contDiffAt (x:=scalePhase h z))
    (n:=j) (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).trans
    (mul_le_mul_of_nonneg_left (hj j hu _) (norm_nonneg _))

theorem chart (g : Composition Q) (p : Left Q)
    (hk : IsCompact K) (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hl : ∃ R, ∀ y ∈ K, Limited R (a y)) (flip : Bool) :
    Expands Q (Chart a K flip) := by
  apply expands g
  intro n N
  obtain ⟨R,hr⟩ := hl
  obtain ⟨C,hC,hj⟩ := chart_jets hk ha hr N
  have hc := zero_lt_one.trans_le hC
  let D := 1+‖Complex.ofRealCLM‖*C
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_range] with h r X S hs
  obtain ⟨y,hy,rfl,rfl⟩ := hs
  have ht := p.test r.1 (hr y hy)
  have hs : ContDiff ℝ ∞ (realSymbol (a y)) := Complex.ofRealCLM.contDiff.comp (hr y hy).smooth
  have hu := fixed_jet (hr y hy).smooth (hj y hy) r
  cases flip with
  | false =>
    apply exactly r n hd.le (isClosed_tsupport _) _ ht
    refine ⟨hs,?_,fun i hi z => (hu i hi z).trans (le_add_of_nonneg_left zero_le_one)⟩
    intro z hz
    apply subset_tsupport
    change a y z ≠ 0
    exact fun he => hz (by simp [he])
  | true =>
    have ht' : Q h ((fun _ => (1:ℂ)) - realSymbol (a y)) = 1 - action h (a y) := by
      rw [p.subtract _ r.1,p.one r.1];exact congrArg (fun T => 1-T) ht
    apply exactly r n hd.le (isClosed_tsupport _) _ ht'
    refine ⟨contDiff_const.sub hs,?_,?_⟩
    · intro z hz
      apply subset_tsupport
      change 1-a y z ≠ 0
      intro he
      apply hz
      change (1:ℂ)-(a y z:ℂ) = 0
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,he,Complex.ofReal_zero]
    intro i hi z
    change ‖iteratedFDeriv ℝ i
      ((fun _ : Pair => (1:ℂ)) - (realSymbol (a y) ∘ scalePhase h)) z‖ ≤ _
    rw [iteratedFDeriv_sub contDiff_const
      (contDiff_infty.mp (hs.comp (scalePhase h).contDiff) i),Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (constant_jets i z) (hu i hi z))

end Helmholtz.StaticConstruction.Standard.Fixed
end
