import NextB3Arc

/-! Uniform short-arc estimate, main.tex 1751–1760. No dependence on k
or on a particular medium is allowed in the selected chart constants. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open Helmholtz.Simple.PhaseLift (edgeMeasure)
open MeasureTheory Filter Set Metric
open scoped Real
set_option maxHeartbeats 1000000

structure ChartSizes where
  R : ℝ
  α : ℝ
  β : ℝ
  u : ℝ
  M : ℝ
  r : ℝ
  d : ℝ
  hR : 0 < R
  ha : 0 < α
  hu : 0 < u
  hw : u < R * Real.sqrt α
  hm : 0 ≤ M
  hr : 0 < r
  hd : 0 < d

def LocalCharts {ι : Type} (s : ChartSizes) (F : Optics) (Ω : ι → Set ℝ)
    (D L T : ℝ) : Prop :=
  ∀ q : PairX, Distinct D q → ∀ i : ι,
    ∀ (a : ℝ → ℝ) (b : ℝ → ℂ), Controlled 3 T a → Controlled 1 T b →
      Function.Periodic a L → Function.Periodic b L →
      tsupport a ⊆ Ω i → tsupport b ⊆ Ω i →
      OffChart F q a b L s.r s.M s.d ∨
      CenterChart F q a b L s.R s.α s.β s.u s.M s.r ∨
      AdaptiveChart F q a b L s.R s.α s.β s.u s.M s.r

theorem finite_from_charts {D : ℝ} (hD : 1 < D) (hF : FresnelLimit) (s : ChartSizes) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {F : Optics} {Ω : ι → Set ℝ} {L T : ℝ},
      PeriodicOptics F D L → LocalCharts s F Ω D L T →
      ∀ k : ℝ, 1 ≤ k → FinitePhase F Ω D L k T C := by
  have hr := s.hr
  have hm := s.hm
  have hd := s.hd
  have hu : 1 ≤ 2*D := by linarith
  obtain ⟨C,hC,hcenter⟩ := centered_arc (β := s.β) (M := s.M) hF s.hR s.ha
    s.hu s.hw hu (le_refl 0) hr
  let E := offCost (-s.r) s.r s.M (recipCost s.M s.d)
  have hr' : -s.r ≤ s.r := by linarith
  have hE : 0 ≤ E := offCost_nonneg hr' hm hd
  refine ⟨max C (3*E^2),hC.trans_le (le_max_left _ _),?_⟩
  intro «ι» F «Ω» L T hw hchart k hk
  intro q hq hscale i a b ha hb ha' hb' hsa hsb
  have hk₀ := zero_lt_one.trans_le hk
  have hρ := hq.gap
  have hρ' : gapRadius q ≤ 2*D := by
    have hx : ‖q.1‖ < D := by simpa using hq.1
    have hy : ‖q.2‖ < D := by simpa using hq.2.1
    exact (norm_sub_le q.1 q.2).trans (by linarith)
  have hφ : Function.Periodic (F.phase q) L := by
    intro t
    simp only [Optics.phase,(hw q.1 hq.1).2.2.2 t,(hw q.2 hq.2.1).2.2.2 t]
  have hscale₀ := zero_lt_one.trans_le hscale
  have hs : 0 < gapRadius q * Real.sqrt (k*gapRadius q) := by positivity
  have hn : 0 ≤ scaleLoss k (gapRadius q) := by
    rw [← budget_scale,budget_eq hscale₀]
    exact mul_nonneg (sq_nonneg _) (reduced_bounds hscale hs hk).1.le
  rcases hchart q hq i a b ha hb ha' hb' hsa hsb with hoff|hc|had
  · obtain ⟨hz,t,v,w,z,g,h,G,ht,hp,hv,hl,hf,hg,he,he',hc',hB,hG,hj⟩ := hoff
    have h₀ := nonstationary hr' hm hd hk₀ (abs_pos.mpr hscale₀.ne') hp hv hl
      hf hg he he' hc' hB hG hj
    rw [abs_of_pos hscale₀] at h₀
    have heq : ∑ j : Bool, F.contribution k q a j = 0 := by
      simp [Optics.contribution,hz]
    rw [heq,sub_zero,abs_of_nonneg (sq_nonneg _),recentered hρ hφ ha' hb' ht]
    refine (square_off hscale hs hk hE h₀).trans ?_
    rw [budget_scale]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hn
  · obtain ⟨e,σ,p,J,A,G,hz,hp,hσ,ht,hψ,hB,hA,hA',hφ',hJ,hJ',hw',hl,hr₀,
      htJ,htA,hcor,hW,hW',href⟩ := hc
    have h₁ := hcenter k (gapRadius q) (k*gapRadius q)
      (gapRadius q * Real.sqrt (k*gapRadius q)) σ ⟨hρ,hρ'⟩ rfl hscale rfl hσ p
      (arcPhase (F.phase q) (gapRadius q) (F.endpoint q e)) J A
      (arcComplex b (F.endpoint q e)) G hψ hB hA hφ' hJ hJ' hw' hl hr₀ htJ htA
      hcor (fun _ ↦ ⟨hW,hW'⟩) (fun _ ↦ href) 0 (by simp)
    have heq : (fun t ↦ ((A t).v:ℂ)) = arcReal a (F.endpoint q e) := by
      funext t
      rw [hA'] <;> rfl
    rw [heq,add_zero,hA' 0,zero_add,hp,budget_scale] at h₁
    rw [one_contribution (e:=e) hz,recentered hρ hφ ha' hb' ht]
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  · obtain ⟨X,hlarge,hsmall⟩ := had.choose (gapRadius q * Real.sqrt (k*gapRadius q))
    let t := F.endpoint q X.e
    let ψ := X.param.phase (F.phase q) (gapRadius q) t
    let B := X.param.corr b t
    have hψ : Continuous ψ := by
      have hcont := X.travel
      have hparam := X.param.continuous
      unfold ψ ArcParam.phase arcPhase
      fun_prop
    have hB : Continuous B :=
      (Complex.continuous_ofReal.comp X.param.speed).mul
        (hb.cont.comp (X.param.continuous.add continuous_const))
    have hA : Continuous (fun x => (X.A x).v) := by
      simp_rw [X.aval]
      exact X.param.speed.mul (ha.cont.comp (X.param.continuous.add continuous_const))
    have h₁ := hcenter k (gapRadius q) (k*gapRadius q)
      (gapRadius q * Real.sqrt (k*gapRadius q)) X.σ ⟨hρ,hρ'⟩ rfl hscale rfl X.sign X.p
      ψ X.J X.A B X.G hψ hB hA X.phase X.hjet X.hval X.ajet X.left X.right
      X.hcap X.acap X.correction hlarge hsmall 0 (by simp)
    simp_rw [X.aval] at h₁
    rw [add_zero,X.param.leading_eq X.hessian,budget_scale] at h₁
    rw [one_contribution X.outside,recentered hρ hφ ha' hb' X.cut,
      X.param.push X.travel ha.cont hb.cont]
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)

#print axioms finite_from_charts
end Helmholtz.Simple.Upper
end
