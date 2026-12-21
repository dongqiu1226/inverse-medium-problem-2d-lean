import PhysicalLocal
import PhysicalReadings
import GreenJets

/-! Independence of the left calculus from the choice of extension of the
quantizer. The Gårding estimate only uses the actual compact test action.
The Taylor estimates use independent Schwartz probes and do not presuppose
that the extensions agree on arbitrary symbols. -/
noncomputable section
open Set MeasureTheory FourierTransform Helmholtz.P1S4Mode
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open scoped ContDiff SchwartzMap InnerProduct Real
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option maxHeartbeats 1800000
variable {Q R : Quantizer} {d e j n : ℕ} {B ε : ℝ} {a : Symbol}

theorem probe_unique {U V : Op}
    (h : ∀ u v : 𝓢(Plane,ℂ), probeOp u v U = probeOp u v V) : U = V := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  apply ContinuousLinearMap.ext
  intro x
  refine hd.induction_on (p:=fun v => U v = V v) x (isClosed_eq U.continuous V.continuous) ?_
  intro v
  apply ext_inner_left ℂ
  intro y
  refine hd.induction_on (p:=fun u => inner ℂ u (U (v.toLp 2 volume)) = inner ℂ u (V (v.toLp 2 volume))) y ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  exact fun u => h u v

theorem WeakFourier.agree (q : WeakFourier Q d) (r : WeakFourier R e)
    (he : InRange ε) (ha : Seminorm n B a) (hd : d ≤ n) (hr : e ≤ n) :
    Q ε a = R ε a := by
  apply probe_unique
  intro u v
  exact (q ε he u v B a (lower_seminorm ha hd le_rfl)).trans
    (r ε he u v B a (lower_seminorm ha hr le_rfl)).symm

theorem WeakFourier.transfer (q : WeakFourier Q d) (r : WeakFourier R e)
    (t : BinaryTaylor R j) : BinaryTaylor Q (d+e+j) := by
  intro n B hB
  obtain ⟨D,hD,h⟩ := t n B hB
  refine ⟨D,hD,?_⟩
  intro ε he
  constructor
  · intro m hm f g hf hg
    have hp : poly ε (fun k => Q ε (rawProduct k f g)) m =
        poly ε (fun k => R ε (rawProduct k f g)) m := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact congrArg (fun X : Op => ε^k • X)
        (q.agree r he (rawProduct_seminorm (N:=d+e) (k:=k) hf hg hB.le (by omega))
          (by omega) (by omega))
    rw [hp,q.agree r he hf (by omega) (by omega),q.agree r he hg (by omega) (by omega)]
    exact (h ε he).1 m hm f g (lower_seminorm hf (by omega) le_rfl)
      (lower_seminorm hg (by omega) le_rfl)
  · intro f hf
    have hp : poly ε (fun k => Q ε (rawAdjoint k f)) n =
        poly ε (fun k => R ε (rawAdjoint k f)) n := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact congrArg (fun X : Op => ε^k • X)
        (q.agree r he (rawAdjoint_seminorm (N:=d+e) (k:=k) hf hB.le (by omega))
          (by omega) (by omega))
    rw [hp,q.agree r he hf (by omega) (by omega)]
    exact (h ε he).2 f (lower_seminorm hf (by omega) le_rfl)

/-- Ordinary sharp Gårding on the physical left Fourier integral. -/
def TestGarding : Prop :=
  ∃ J : ℕ, ∃ D > (0:ℝ), ∀ h, InRange h → ∀ f : Pair → ℝ,
    ContDiff ℝ ∞ f → HasCompactSupport f → FixedJets J 1 f →
      (∀ z, 0 ≤ f z) → ∀ u, -(D*h*‖u‖^2) ≤ form (action h f) u

theorem TestGarding.positive (g : TestGarding) (q : Left Q) : Positive Q := by
  obtain ⟨J,D,hD,h⟩ := g
  refine ⟨J,D,hD,?_⟩
  intro ε he f hf hk hj hp u
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  have lim : Limited R f := ⟨hf,fun z hz => by
    by_contra hn
    exact hz.not_ge (hR z (subset_tsupport _ hn))⟩
  unfold realSymbol
  rw [q.test he.1 lim]
  exact h ε he f hf hk hj hp u

/-- Compact probes avoid imposing any symbol bound on a spatial
multiplier. The right-hand side fixes the Fourier normalization. -/
def TestedAction (ε : ℝ) (a : Symbol) (U : Op) : Prop :=
  ∀ φ : Plane → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : 𝓢(Plane,ℂ),
    Integrable (density ε φ v a) ((volume : Measure Plane).prod volume) ∧
    (∫ y : Plane, φ y * U (v.toLp 2 volume) y) = ∫ y : Pair, density ε φ v a y ∂((volume : Measure Plane).prod volume)

variable {U V : Op} {b : Symbol}

theorem TestedAction.unique (h : TestedAction ε a U) (k : TestedAction ε a V) : U = V := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  apply ContinuousLinearMap.ext
  intro x
  refine hd.induction_on (p:=fun v => U v = V v) x (isClosed_eq U.continuous V.continuous) ?_
  intro v
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro φ hφ hk
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hk.comp_left (map_zero _)
  have hs := Complex.ofRealCLM.contDiff.comp hφ
  simpa only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.real_smul] using!
    (h _ hs hc v).2.trans (k _ hs hc v).2.symm

theorem test_integrable (φ : Plane → ℂ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (X : State) : Integrable (fun y => φ y * X y) :=
  ((Lp.memLp X).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ.continuous hk

theorem TestedAction.add (h : TestedAction ε a U) (k : TestedAction ε b V) :
    TestedAction ε (a+b) (U+V) := by
  intro φ hφ hk v
  obtain ⟨hi,he⟩ := h φ hφ hk v
  obtain ⟨ki,ke⟩ := k φ hφ hk v
  have de : density ε φ v (a+b) = density ε φ v a + density ε φ v b := by
    funext y; simp only [density,Pi.add_apply,mul_add]
  rw [de]
  refine ⟨hi.add ki,?_⟩
  rw [integral_add' hi ki,← he,← ke,← integral_add (test_integrable _ hφ hk _)
    (test_integrable _ hφ hk _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (U (v.toLp 2 volume)) (V (v.toLp 2 volume))] with x hx
  change φ x * (U (v.toLp 2 volume) + V (v.toLp 2 volume)) x = _
  rw [hx,Pi.add_apply,mul_add]

theorem TestedAction.smul (h : TestedAction ε a U) (t : ℝ) :
    TestedAction ε (t • a) (t • U) := by
  intro φ hφ hk v
  obtain ⟨hi,he⟩ := h φ hφ hk v
  have de : density ε φ v (t • a) = t • density ε φ v a := by
    funext y; simp only [density,Pi.smul_apply,mul_smul_comm]
  rw [de]
  refine ⟨hi.smul t,?_⟩
  simp only [Pi.smul_apply,integral_smul,← he]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul t (U (v.toLp 2 volume))] with x hx
  change φ x * (t • U (v.toLp 2 volume)) x = _
  rw [hx,Pi.smul_apply,mul_smul_comm]

theorem test_extension (ε : ℝ) :
    ∃ L : Symbol →ₗ[ℝ] Op, ∀ a U, TestedAction ε a U → L a = U := by
  have hz : TestedAction ε 0 0 := by
    intro φ hφ hk v
    have de : density ε φ v 0 = 0 := by funext y; simp [density]
    rw [de]
    refine ⟨by simp,?_⟩
    simp only [Pi.zero_apply,integral_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
    change φ x * (0 : State) x = 0
    simp only [hx,Pi.zero_apply,mul_zero]
  let S : Submodule ℝ Symbol := {
    carrier := {a | ∃ U, TestedAction ε a U}
    zero_mem' := ⟨0,hz⟩
    add_mem' := by
      rintro a b ⟨U,hU⟩ ⟨V,hV⟩
      exact ⟨_,hU.add hV⟩
    smul_mem' := by
      rintro t a ⟨U,hU⟩
      exact ⟨_,hU.smul t⟩ }
  choose F hF using fun a : S => show ∃ U, TestedAction ε a.val U from a.property
  let f : S →ₗ[ℝ] Op := {
    toFun := F
    map_add' := fun a b => (hF (a+b)).unique ((hF a).add (hF b))
    map_smul' := fun t a => (hF (t • a)).unique ((hF a).smul t) }
  obtain ⟨L,hL⟩ := f.exists_extend
  refine ⟨L,?_⟩
  intro a U ha
  let x : S := ⟨a,U,ha⟩
  exact (DFunLike.congr_fun hL x).trans ((hF x).unique ha)
theorem tested_from_reads (h : Reads ε a U) : TestedAction ε a U := by
  intro φ hφ hk v
  obtain ⟨hi,he⟩ := h.test hφ hk v
  exact ⟨hi,he.trans (integral_prod_symm _ hi).symm⟩

theorem physical_test (ha : ContDiff ℝ ∞ a)
    (bd : ∀ φ : Plane → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ b : Plane → ℝ, Integrable b ∧ ∀ x ξ, ‖φ x‖ * ‖a (x,ξ)‖ ≤ b x)
    (act : ∀ v : 𝓢(Plane,ℂ), ∀ᵐ x : Plane ∂volume,
      U (v.toLp 2 volume) x =
        ∫ ξ : Plane, mode x ξ * a (x,(2*π*ε) • ξ) * (𝓕 v) ξ) :
    TestedAction ε a U := by
  intro φ hφ hk v
  obtain ⟨b,hb,hle⟩ := bd φ hφ hk
  have hp : Continuous (probePoint ε) := by unfold probePoint; fun_prop
  have hc : Continuous (density ε φ v a) :=
    (((hφ.continuous.comp continuous_fst).mul mode_continuous).mul
      ((𝓕 v).continuous.comp continuous_snd)).mul (ha.continuous.comp hp)
  have hi : Integrable (density ε φ v a) ((volume : Measure Plane).prod volume) := by
    refine (hb.mul_prod (𝓕 v).integrable.norm).mono' hc.aestronglyMeasurable ?_
    filter_upwards with y
    simp only [density,norm_mul,mode_norm,mul_one,probePoint]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hle _ _) (norm_nonneg _)
  refine ⟨hi,?_⟩
  refine Eq.trans ?_ (integral_prod _ hi).symm
  apply integral_congr_ae
  filter_upwards [act v] with x hx
  rw [hx,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [density,probePoint]
  ring

theorem tested_from_fourier (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (act : FourierActs a ε U) : TestedAction ε a U := by
  apply physical_test ha
  · intro φ hφ hs
    obtain ⟨z,hz⟩ := ha.continuous.norm.exists_forall_ge_of_hasCompactSupport hk.norm
    exact ⟨_,(hφ.continuous.integrable_of_hasCompactSupport hs).norm.mul_const ‖a z‖,
      fun x ξ => mul_le_mul_of_nonneg_left (hz (x,ξ)) (norm_nonneg _)⟩
  intro v
  filter_upwards [act (v.toLp 2 volume)] with x hx
  refine hx.2.trans ?_
  rw [SchwartzMap.toLp_fourier_eq]
  apply integral_congr_ae
  filter_upwards [(𝓕 v).coeFn_toLp 2 volume] with ξ hξ
  rw [hξ]

theorem tested_from_spatial (ha : ContDiff ℝ ∞ a) (act : SpatialActs a U) :
    TestedAction ε a U := by
  apply physical_test ha
  · intro φ hφ hs
    have hc : Continuous (fun x : Plane => ‖φ x‖ * ‖a (x,0)‖) :=
      hφ.continuous.norm.mul (ha.continuous.comp (continuous_id.prodMk continuous_const)).norm
    refine ⟨_,hc.integrable_of_hasCompactSupport hs.norm.mul_right,?_⟩
    intro x ξ
    rw [act.1 (x,ξ)]
  intro v
  filter_upwards [act.2 (v.toLp 2 volume),v.coeFn_toLp 2 volume] with x hx hv
  rw [hx,hv]
  have e : v x = ∫ ξ : Plane, mode x ξ * (𝓕 v) ξ := by
    have h := congrArg (fun f : Plane → ℂ => f x)
      (v.continuous.fourierInv_fourier_eq v.integrable (𝓕 v).integrable)
    refine h.symm.trans ?_
    rw [Real.fourierInv_eq]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [mode,real_inner_comm ξ x,Circle.smul_def]
    rfl
  rw [e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [act.1 (x,(2*π*ε) • ξ)]
  ring

theorem realize_left (w : WeakFourier R e) :
    ∃ T : Quantizer, Linear T ∧ Left T ∧ WeakFourier T e := by
  choose L hL using test_extension
  let T : Quantizer := fun ε a => L ε a
  refine ⟨T,fun ε _ => ⟨L ε,fun _ => rfl⟩,⟨?_,?_,?_⟩,?_⟩
  · exact fun ε _ a b => map_sub (L ε) a b
  · exact fun ε _ a X ha hk act => hL ε a X (tested_from_fourier ha hk act)
  · exact fun ε _ a X ha act => hL ε a X (tested_from_spatial ha act)
  intro ε he u v B a ha
  have eq : T ε a = R ε a := hL ε _ _ (tested_from_reads (read_of_seminorm w he ha))
  rw [eq]
  exact w ε he u v B a ha

#print axioms realize_left

#print axioms WeakFourier.transfer
#print axioms TestGarding.positive
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end

noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)

open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast lifted powerEnergy)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular general)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open scoped ContDiff Topology
open Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
namespace Helmholtz.Main
set_option maxHeartbeats 4000000

/-- The Taylor theorem may use its own quantizer extension and finite
jet cutoff. The physical Gårding inequality uses no extension at all. -/
theorem stability_independent_calculus {Y : Radial.Profile} {R : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts Y) {e j : ℕ}
    (hG : SimpleGreen)
    (hR : WeakFourier R e) (ht : BinaryTaylor R j)
    (g : TestGarding)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (Y 0) V) :
    PhysicalStability ∧ Block41.Proposition41 := by
  obtain ⟨T,lT,leftT,hT⟩ := realize_left hR
  exact stability_on_readings shortening tube composition c
    (physical_rules hG.scalar lT leftT hT
      (hT.transfer hR ht) (g.positive leftT)) speed lap spec hankel

#print axioms stability_independent_calculus
end Helmholtz.Main
end
