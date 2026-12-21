import FinishB3Stationary

/-!
main.tex 1432, 1741–1760, 1852–1864. Class C.
Use actual one-variable derivatives for the two amplitudes. On the test side
start with an L² class on the open unit disk, compute both the Hilbert–Schmidt
kernel and the normal integral there, and use extension by zero only for the
negative Sobolev norm. No supported representative is required as an input.
-/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Helmholtz.Simple.PhaseLift (edgeMeasure)
open Incoming Incoming.Boundary MeasureTheory Set Filter Metric
open scoped ContDiff Real
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {s : Survey} {S : Set Medium} {A : ℝ}

def ArcBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (T : ℝ) (f : ℝ → E) : Prop :=
  ContDiff ℝ r f ∧ ∀ j : ℕ, j ≤ r → ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ T

theorem ArcBound.control {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {f : ℝ → E} (h : ArcBound r A f) : Controlled r A f := by
  induction r generalizing f with
  | zero =>
    rw [Controlled]
    exact ⟨h.1.continuous,by simpa only [iteratedDeriv_zero] using h.2 0 le_rfl⟩
  | succ r ih =>
    rw [Controlled]
    have hf : ContDiff ℝ r f := h.1.of_le (by exact_mod_cast Nat.le_succ r)
    have hg : ContDiff ℝ r (deriv f) := ContDiff.deriv' (by simpa using h.1)
    refine ⟨h.1.differentiable (by simp),ih ⟨hf,fun j hj => h.2 j (hj.trans (Nat.le_succ r))⟩,
      ih ⟨hg,?_⟩⟩
    intro j hj
    simpa only [iteratedDeriv_succ'] using h.2 (j+1) (Nat.succ_le_succ hj)

theorem arc_derivative_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {f : ℝ → E} (h : Controlled r A f) (j : ℕ) (hj : j ≤ r) :
    ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ A := by
  induction r generalizing f j with
  | zero =>
    have he : j = 0 := by omega
    simpa only [he,iteratedDeriv_zero] using h.value
  | succ r ih =>
    cases j with
    | zero => simpa only [iteratedDeriv_zero] using h.value
    | succ j =>
      rw [Controlled] at h
      rw [iteratedDeriv_succ']
      exact ih h.2.2 j (by omega)

theorem nonzero_arc (s : Survey) (a : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∃ f : ℝ → ℝ, ArcBound 3 T f ∧
      Function.Periodic f (arclength s.b) ∧ tsupport f ⊆ patch (arclength s.b) s.δ a ∧
      f a = 1 := by
  have hb : 0 < s.b := zero_lt_one.trans (s.hd.trans s.hb)
  have hL : 0 < arclength s.b := by unfold arclength; positivity
  have hf := localized_regular s.hδ (arclength s.b) a
  have hp := localized_periodic s.hδ hL a
  obtain ⟨T,hT,ht⟩ := periodic_control hL 3 hf hp
  exact ⟨T,hT,localized s.hδ (arclength s.b) a,⟨contDiff_infty.mp hf 3,arc_derivative_bound ht⟩,hp,
    localized_support s.hδ _ a,localized_center s.hδ _ a⟩

def ArcEstimate (s : Survey) (S : Set Medium) :=
  ∀ T : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ n ∈ S, ∀ k : ℝ,
    ∀ q : PairX, Distinct s.D q → 1 ≤ k*gapRadius q → ∀ i A B : ℝ, A+B ≤ T →
      ∀ (a : ℝ → ℝ) (b : ℝ → ℂ), ArcBound 3 A a → ArcBound 1 B b →
        Function.Periodic a (arclength s.b) → Function.Periodic b (arclength s.b) →
        tsupport a ⊆ patch (arclength s.b) s.δ i → tsupport b ⊆ patch (arclength s.b) s.δ i →
        let F := s.model n
        |‖oscillatory (edgeMeasure (arclength s.b)) (F.phase q) k a b‖^2 -
          ∑ e : Bool, F.contribution k q a e| ≤ C*scaleLoss k (gapRadius q)

theorem ShortArcs.derivatives (h : ShortArcs s S) : ArcEstimate s S := by
  intro T
  obtain ⟨C,hC,hh⟩ := h T
  refine ⟨C,hC,?_⟩
  intro n hn k q hq hk i A B hAB a b ha hb
  have hA := (norm_nonneg _).trans (ha.control.value 0)
  have hB := (norm_nonneg _).trans (hb.control.value 0)
  exact hh n hn k q hq hk i a b (ha.control.mono (by linarith)) (hb.control.mono (by linarith))

abbrev diskOne := ball (0:Plane) 1
abbrev diskLebesgue : Measure Plane := volume.restrict diskOne
abbrev DiskContrast := Lp ℝ 2 diskLebesgue

theorem disk_extension_mem (v : DiskContrast) :
    MemLp (diskOne.indicator (fun x => v x)) 2 (volume : Measure Plane) :=
  (memLp_indicator_iff_restrict measurableSet_ball).mpr (Lp.memLp v)

def diskExtension (v : DiskContrast) : Contrast := (disk_extension_mem v).toLp _

theorem disk_extension_ae (v : DiskContrast) :
    (fun x => diskExtension v x) =ᵐ[volume] diskOne.indicator (fun x => v x) :=
  (disk_extension_mem v).coeFn_toLp

theorem disk_extension_norm (v : DiskContrast) : ‖diskExtension v‖ = ‖v‖ := by
  have h₁ : ‖diskExtension v‖^2 = ∫ x : Plane, ‖diskExtension v x‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜:=ℝ)
      (diskExtension v) (diskExtension v)
  have h₂ : ‖v‖^2 = ∫ x : Plane, ‖v x‖^2 ∂diskLebesgue := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜:=ℝ) v v
  have hh : ‖diskExtension v‖^2 = ‖v‖^2 := by
    rw [h₁,h₂]
    change _ = ∫ x in diskOne, ‖v x‖^2
    rw [← integral_indicator (show MeasurableSet diskOne from measurableSet_ball)]
    apply integral_congr_ae
    filter_upwards [disk_extension_ae v] with x hx
    by_cases h : x ∈ diskOne <;> simp [hx,h]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hh

theorem disk_extension_supported (v : DiskContrast) : Supported (diskExtension v) := by
  filter_upwards [disk_extension_ae v] with x hx
  intro h
  have hn : x ∉ diskOne := fun a => (not_lt_of_ge h) (mem_ball_zero_iff.mp a)
  exact hx.trans (indicator_of_notMem hn _)

theorem disk_extension_sup {v : DiskContrast} (hv : MemLp (fun x => v x) ⊤ diskLebesgue) :
    ∀ᵐ x ∂(volume : Measure Plane),
      |diskExtension v x| ≤ (eLpNorm (fun z => v z) ⊤ diskLebesgue).toReal := by
  have hb := ae_le_lpNorm_exponent_top hv
  rw [← toReal_eLpNorm hv.aestronglyMeasurable] at hb
  have hh : ∀ᵐ x ∂(volume : Measure Plane), x ∈ diskOne →
      |v x| ≤ (eLpNorm (fun z => v z) ⊤ diskLebesgue).toReal := by
    apply (ae_restrict_iff' measurableSet_ball).mp
    simpa only [Real.norm_eq_abs] using hb
  filter_upwards [disk_extension_ae v,hh] with x hx hm
  rw [hx]
  by_cases h : x ∈ diskOne
  · rw [indicator_of_mem h]
    exact hm h
  rw [indicator_of_notMem h,abs_zero]
  exact ENNReal.toReal_nonneg

theorem disk_response (P : Helmholtz.Paper.Stationary.Probe) (v : DiskContrast) (p : PairY) :
    response (Helmholtz.Paper.Stationary.interior s.D) P (diskExtension v) p =
      response diskLebesgue P v p := by
  unfold response Helmholtz.Paper.Stationary.interior diskLebesgue
  rw [← integral_indicator (show MeasurableSet (ball (0:Plane) s.D) from measurableSet_ball),
    ← integral_indicator (show MeasurableSet diskOne from measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards [disk_extension_ae v] with x hx
  by_cases h : x ∈ diskOne
  · have hD : x ∈ ball (0:Plane) s.D := mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp h).trans s.hd)
    simp only [indicator_of_mem hD,indicator_of_mem h,columnProduct,hx]
  by_cases hD : x ∈ ball (0:Plane) s.D
  · simp [hD,h,columnProduct,hx]
  simp [hD,h]

def diskObservation (s : Survey) (n : Medium) (k : ℝ) (v : DiskContrast) :=
  Z diskLebesgue (edgeMeasure (arclength s.b)) ((s.model n).field s.D k false) k v

theorem disk_observed (n : Medium) (k : ℝ) (v : DiskContrast) :
    observed (s.model n) s.D (arclength s.b) k (diskExtension v) = diskObservation s n k v := by
  unfold observed diskObservation Z Helmholtz.Paper.Stationary.mass
  simp_rw [disk_response (s:=s)]

theorem disk_normal (J : Plane → Plane → ℝ) (v : DiskContrast) (x : Plane) :
    (∫ z : Plane, (2/J x z)*diskExtension v z) =
      ∫ z : Plane, (2/J x z)*v z ∂diskLebesgue := by
  unfold diskLebesgue
  rw [← integral_indicator (show MeasurableSet diskOne from measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards [disk_extension_ae v] with z hz
  by_cases h : z ∈ diskOne <;> simp [hz,h]

def DiskEstimate (s : Survey) (S : Set Medium) :=
  ∃ D : ℝ, 0 < D ∧ ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k →
    ∀ v : DiskContrast,
    let Z₀ := diskObservation s n k v
    negativeHalf (diskExtension v) ≤ D*(Z₀+k^(-(1/2:ℝ))*‖v‖) ∧
    (MemLp (fun x => v x) ⊤ diskLebesgue →
      ∀ g : Scalar, ContDiff ℝ ∞ g → tsupport g ⊆ ball (0:Plane) s.D →
        |∫ x : Plane, (∫ z : Plane, (2/s.j n x z)*v z ∂diskLebesgue)*g x| ≤
          D*Z₀*Real.sqrt (testRiesz g)+D*k⁻¹*
            (eLpNorm (fun z => v z) ⊤ diskLebesgue).toReal*(∫ x, |g x|))

theorem NormalTests.disk (h : NormalTests s S) : DiskEstimate s S := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨D,hD,?_⟩
  intro n hn k hk v
  obtain ⟨h₁,h₂⟩ := hd n hn k hk (diskExtension v) (disk_extension_supported v)
  refine ⟨?_,?_⟩
  · rw [disk_extension_norm,disk_observed] at h₁
    exact h₁
  intro hv g hg hs
  have he := h₂ _ ENNReal.toReal_nonneg (disk_extension_sup hv) g hg hs
  simp_rw [disk_normal,disk_observed] at he
  exact he

/-- A single choice of the larger disk and boundary works for both estimates. -/
theorem arc_and_disk (hs : SimpleFamily S) (hf : SmoothBound S A)
    (hp : LinearPeano) (hj : JacobiSignFormula) (hn : NormalVariationFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity) (hF : FiniteMorse.RealArc.FresnelLimit) :
    ∃ γ c M δ, ∃ hg : 0 < γ, ∃ hc : 0 < c, ∃ hδ : 0 < δ,
      let s := (instrument γ c M hg hc).withPatch δ hδ
      ArcEstimate s S ∧ DiskEstimate s S := by
  obtain ⟨γ,c,M,δ,hg,hc,hδ,ha,hb⟩ := short_and_stationary hs hf hp hj hn hw hl hF
  exact ⟨γ,c,M,δ,hg,hc,hδ,ha.derivatives,hb.disk⟩

#print axioms ArcBound.control
#print axioms arc_derivative_bound
#print axioms nonzero_arc
#print axioms ShortArcs.derivatives
#print axioms disk_extension_mem
#print axioms disk_extension_ae
#print axioms disk_extension_norm
#print axioms disk_extension_supported
#print axioms disk_extension_sup
#print axioms disk_response
#print axioms disk_observed
#print axioms disk_normal
#print axioms NormalTests.disk
#print axioms arc_and_disk
end Helmholtz.Simple.Upper.Uniform
end
