import NextB3Arc

/-! Uniform finite differentiability under a change of parameter.
No fourth derivative of the transformed leading amplitude is used. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1300000

variable {K : Type} [NormedField K] [NormedAlgebra ℝ K] {g : ℝ → K}
  {a : ℝ → ℝ} {b : ℝ → ℂ} {W T M R ρ : ℝ} {U : ArcParam} {n : ℕ}

def composeCost (T W : ℝ) : ℕ → ℝ
  | 0 => T
  | n+1 => max (composeCost T W n) ((2:ℝ)^n * W * composeCost T W n)

theorem ctrl_diff (h : Controlled (n+1) T g) : Differentiable ℝ g := by
  rw [Controlled] at h
  exact h.1

theorem ctrl_next (h : Controlled (n+1) T g) : Controlled n T (deriv g) := by
  rw [Controlled] at h
  exact h.2.2

theorem ctrl_compose (hg : Controlled n T g)
    (hw : Controlled n W (fun t => algebraMap ℝ K (U.w t))) (t : ℝ) :
    Controlled n (composeCost T W n) (fun x => g (U.t x+t)) := by
  induction n generalizing g with
  | zero =>
    rw [Controlled,composeCost]
    exact ⟨hg.cont.comp (U.continuous.add continuous_const),fun x => hg.value _⟩
  | succ n ih =>
    have hd (x : ℝ) : HasDerivAt (fun y => g (U.t y+t))
        (algebraMap ℝ K (U.w x) * deriv g (U.t x+t)) x := by
      have he := ((ctrl_diff hg (U.t x+t)).hasDerivAt).hasFDerivAt.comp_hasDerivAt x
        ((U.regular x).add_const t)
      simpa only [Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.one_apply,Algebra.smul_def] using he
    rw [Controlled,composeCost]
    refine ⟨fun x => (hd x).differentiableAt,
      (ih hg.down hw.down).mono (le_max_left _ _),?_⟩
    have he : deriv (fun x => g (U.t x+t)) =
        fun x => algebraMap ℝ K (U.w x) * deriv g (U.t x+t) :=
      funext fun x => (hd x).deriv
    rw [he]
    exact (hw.down.multiply (ih (ctrl_next hg) hw.down)).mono (le_max_right _ _)

def leadCap (T W : ℝ) := (2:ℝ)^3*W*composeCost T W 3
def corrCap (T W : ℝ) := (2:ℝ)^1*W*composeCost T W 1

theorem ctrl_ampl (ha : Controlled 3 T a) (hw : Controlled 3 W U.w) (t : ℝ) :
    Controlled 3 (leadCap T W) (U.ampl a t) :=
  hw.multiply (ctrl_compose (U:=U) ha hw t)

theorem ctrl_corr (hb : Controlled 1 T b) (hw : Controlled 3 W U.w) (t : ℝ) :
    Controlled 1 (corrCap T W) (U.corr b t) :=
  hw.down.down.complexify.multiply
    (ctrl_compose (U:=U) hb hw.down.down.complexify t)

def sample (f : ℝ → ℝ) : Trace := fun x => ⟨f x,deriv f x,deriv (deriv f) x⟩

theorem sample_whole (ha : Controlled 2 T a) (R : ℝ) : Whole R (sample a) := by
  intro x _
  exact ⟨(ctrl_diff ha x).hasDerivAt,(ctrl_diff (ctrl_next ha) x).hasDerivAt,
    (ctrl_next (ctrl_next ha)).cont.continuousAt⟩

theorem sample_bound (ha : Controlled 2 T a) (h : T ≤ M) (R : ℝ) :
    TraceBound R M (sample a) := by
  intro x _
  exact ⟨(ha.value x).trans h,((ctrl_next ha).value x).trans h,
    ((ctrl_next (ctrl_next ha)).value x).trans h⟩

theorem sample_weight (ha : Controlled 3 T a) (h : T ≤ M)
    (hr : 0 ≤ ρ) (hT : ρ*T ≤ M) (R : ℝ) :
    Weighted R M ρ (sample a) := by
  refine ⟨sample_bound ha.down h R,?_⟩
  intro x _
  have hv := ctrl_next (ctrl_next ha)
  exact ⟨_,(ctrl_diff hv x).hasDerivAt,(mul_le_mul_of_nonneg_left
    ((ctrl_next hv).value x) hr).trans hT⟩

theorem sample_near (ha : Controlled 2 T a) (h : T ≤ M)
    (hr : 0 ≤ ρ) (R : ℝ) : Nearby R M ρ (sample a) (sample a) := by
  intro x hx
  obtain ⟨h₁,h₂,_⟩ := sample_bound ha h R x hx
  exact ⟨Coupled.refl h₁ hr,Coupled.refl h₂ hr,fun hf => hf.elim⟩

theorem sample_corrector (hb : Controlled 1 T b) (h : T ≤ M) (R : ℝ) :
    Corrector R M b (deriv b) := by
  exact ⟨fun x _ => (ctrl_diff hb x).hasDerivAt,(ctrl_next hb).cont.continuousOn,
    fun x _ => ⟨(hb.value x).trans h,((ctrl_next hb).value x).trans h⟩⟩

theorem sample_zero {x : ℝ} (hz : a =ᶠ[𝓝 x] fun _ => 0) :
    Vanish (sample a) x := by
  refine ⟨hz.eq_of_nhds,?_⟩
  change deriv a x = 0
  rw [hz.deriv_eq]
  simp

theorem ampl_vanish {x t : ℝ} (U : ArcParam) (hz : U.t x+t ∉ tsupport a) :
    Vanish (sample (U.ampl a t)) x := by
  apply sample_zero
  have hi : ∀ᶠ y in 𝓝 x, U.t y+t ∉ tsupport a :=
    (U.continuous.add continuous_const).continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds (show U.t x+t ∈ (tsupport a)ᶜ from hz))
  filter_upwards [hi] with y hy
  rw [ArcParam.ampl,image_eq_zero_of_notMem_tsupport hy,mul_zero]

theorem straight_w (hW : 1 ≤ W) : Controlled 3 W ArcParam.straight.w :=
  controlled_const _ _ (by change ‖(1:ℝ)‖ ≤ W; simpa using hW)

#print axioms ctrl_compose
#print axioms sample_weight
#print axioms ampl_vanish
end Helmholtz.Simple.Upper.Adaptive
end
