import GeArcOriginal
import GeStationaryOriginal

/-! main.tex 1749–1846. Reduce a periodic arclength integral to the original
coordinate used in the finite Morse calculation. The localization condition
concerns a single period only. It permits a patch crossing zero. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open Helmholtz.Simple.PhaseLift (edgeMeasure)
open MeasureTheory Filter Set Metric
open scoped Real

def arcPhase (φ : ℝ → ℝ) (ρ t : ℝ) (s : ℝ) := φ (s+t)/ρ
def arcReal (a : ℝ → ℝ) (t : ℝ) (s : ℝ) := (a (s+t):ℂ)
def arcComplex (b : ℝ → ℂ) (t : ℝ) (s : ℝ) := b (s+t)

def withinPeriod (a : ℝ → ℝ) (b : ℝ → ℂ) (t l h L : ℝ) :=
  l ≤ h ∧ h ≤ l+L ∧ ∀ s ∈ Ioc h (l+L), a (s+t) = 0 ∧ b (s+t) = 0

theorem recentered {φ a : ℝ → ℝ} {b : ℝ → ℂ} {t l h L k ρ : ℝ}
    (hρ : 0 < ρ) (hp : Function.Periodic φ L) (ha : Function.Periodic a L)
    (hb : Function.Periodic b L) (hw : withinPeriod a b t l h L) :
    oscillatory (edgeMeasure L) φ k a b =
      incident (k*ρ) k l h (arcPhase φ ρ t) (arcReal a t) (arcComplex b t) := by
  obtain ⟨hl,hh,hz⟩ := hw
  let f := fun s ↦ PhaseLift.wave (k*φ s) * ((a s:ℂ)+(k:ℂ)⁻¹*b s)
  have hf : Function.Periodic f L := by
    intro x
    simp only [f,hp x,ha x,hb x]
  have ht := hf.intervalIntegral_add_eq (l+t) 0
  rw [zero_add,show l+t+L=l+L+t by ring,← intervalIntegral.integral_comp_add_right f t,
    intervalIntegral.integral_of_le (hl.trans hh),
    intervalIntegral.integral_of_le (show 0 ≤ L by linarith)] at ht
  have he (s : ℝ) :
      f (s+t) = modulation (k*ρ) (arcPhase φ ρ t) s *
        (arcReal a t s + arcComplex b t s / (k:ℂ)) := by
    have hq : k * φ (s+t) = k*ρ * arcPhase φ ρ t s := by
      unfold arcPhase
      field_simp
    unfold f PhaseLift.wave modulation rate arcReal arcComplex
    rw [hq,Complex.ofReal_mul (k*ρ)]
    congr 2 <;> ring
  change (∫ s in Ioc 0 L, f s) = _
  rw [← ht,incident,modulated,intervalIntegral.integral_of_le hl]
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Ioc l h
  · rw [indicator_of_mem (show s ∈ Ioc l (l+L) from ⟨hs.1,hs.2.trans hh⟩),
      indicator_of_mem hs,he]
  rw [indicator_of_notMem hs]
  by_cases hu : s ∈ Ioc l (l+L)
  · obtain ⟨h₁,h₂⟩ := hz s ⟨lt_of_not_ge (fun h₀ ↦ hs ⟨hu.1,h₀⟩),hu.2⟩
    rw [indicator_of_mem hu]
    simp [f,h₁,h₂]
  exact indicator_of_notMem hu _

theorem budget_scale (k ρ : ℝ) :
    budget (k*ρ) (ρ*Real.sqrt (k*ρ)) k = scaleLoss k ρ := by
  unfold budget scaleLoss loss Helmholtz.Paper.Schur.loss quart excursion
  rw [neg_div,neg_div]
  ring

theorem square_off {L s k E : ℝ} {z : ℂ} (hl : 1 ≤ L) (hs : 0 < s)
    (hk : 1 ≤ k) (he : 0 ≤ E) (hz : ‖z‖ ≤ E*(1/L^2 + 1/(k*L))) :
    ‖z‖^2 ≤ (3*E^2)*budget L s k := by
  have hL := zero_lt_one.trans_le hl
  have hw := width_pos hL
  obtain ⟨hr,hu,_⟩ := reduced_bounds hl hs hk
  have hb := hz.trans (mul_le_mul_of_nonneg_left (nonstat_budget hl hs hk) he)
  rw [budget_eq hL]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  calc
    _ = E^2*width L^2*reduced L s k*reduced L s k := by ring
    _ ≤ E^2*width L^2*reduced L s k*3 :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

/-- Away from both critical points. The normalized phase and derivatives
are real arclength derivatives. The two cutoffs vanish at the chart ends. -/
def OffChart (F : Optics) (q : PairX) (a : ℝ → ℝ) (b : ℝ → ℂ)
    (L r M d : ℝ) : Prop :=
  (∀ e, a (F.endpoint q e) = 0) ∧
  ∃ (t : ℝ) (v w z : ℝ → ℝ) (g h G : ZAmp),
    let f := arcReal a t
    let B := arcComplex b t
    withinPeriod a b t (-r) r L ∧
    First (arcPhase (F.phase q) (gapRadius q) t) v (-r) r ∧ Twice v w z (-r) r ∧
    (∀ s ∈ Icc (-r) r, d ≤ |v s| ∧ |w s| ≤ M ∧ |z s| ≤ M) ∧
    FirstZ f g (-r) r ∧ FirstZ g h (-r) r ∧
    (f (-r) = 0 ∧ f r = 0) ∧ (g (-r) = 0 ∧ g r = 0) ∧
    (∀ s ∈ Icc (-r) r, ‖f s‖ ≤ M ∧ ‖g s‖ ≤ M ∧ ‖h s‖ ≤ M) ∧
    FirstZ B G (-r) r ∧ (B (-r) = 0 ∧ B r = 0) ∧
    (∀ s ∈ Icc (-r) r, ‖B s‖ ≤ M ∧ ‖G s‖ ≤ M)

/-- At the unique possible critical point use the two jets of the translated
Hessian and the amplitude, with the reference jet required only on the small
scale. All hypotheses are on the original functions before integration. -/
def CenterChart (F : Optics) (q : PairX) (a : ℝ → ℝ) (b : ℝ → ℂ)
    (L R α β u M r : ℝ) : Prop :=
  ∃ (e : Bool) (σ : ℝ) (p : Morse R α β) (J A : Trace) (G : ZAmp),
    let t := F.endpoint q e
    let ρ := gapRadius q
    let ψ := arcPhase (F.phase q) ρ t
    let B := arcComplex b t
    a (F.endpoint q (!e)) = 0 ∧ p.h 0 = F.hess q e ∧ |σ| = 1 ∧
    withinPeriod a b t (p.inv (-u)) (p.inv u) L ∧
    Continuous ψ ∧ Continuous B ∧ Continuous (fun s ↦ (A s).v) ∧
    (∀ s, (A s).v = a (s+t)) ∧
    (∀ s ∈ zone R, ψ s = ψ 0 + σ*(p.φ s-p.φ 0)) ∧
    Whole R J ∧ (fun s ↦ (J s).v) = p.h ∧ Whole R A ∧
    Vanish A (p.inv (-u)) ∧ Vanish A (p.inv u) ∧
    TraceBound R M J ∧ TraceBound R M A ∧ Corrector R M B G ∧
    Weighted R M ρ J ∧ Weighted R M ρ A ∧
    (ρ < r → Reference R α β u M ρ J A)

theorem one_contribution {F : Optics} {q : PairX} {a : ℝ → ℝ} {e : Bool}
    (hz : a (F.endpoint q (!e)) = 0) (k : ℝ) :
    ∑ j : Bool, F.contribution k q a j = F.contribution k q a e := by
  cases e <;> simp [Fintype.sum_bool,Optics.contribution] at hz ⊢ <;> simp [hz]

#print axioms recentered
#print axioms square_off
end Helmholtz.Simple.Upper
end
