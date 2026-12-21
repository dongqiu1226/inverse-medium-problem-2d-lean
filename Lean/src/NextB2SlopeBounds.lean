import NextB2JetRules

/-! Only unweighted derivatives of the two arclength lifts have
to be controlled geometrically. All product estimates and support
claims include the value term of the chain rule. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S5Kernel (direction)
open Helmholtz.P1S5Symbol (Regular)
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
set_option maxHeartbeats 2900000

variable {s : Survey} {a : Medium} {p q : Slopes} {B D E L : ℝ}

structure SlopeControl (s : Survey) (p : Slopes) (B : ℝ) : Prop where
  meas : ∀ j, Measurable (Function.uncurry (p j))
  budget : ∀ j r, Budget s 3 (p j r) B

theorem supported_factors (s : Survey) (a : Medium) (p q : Slopes)
    (j : Fin 2) (i : PartE) (r : EndsE) :
    tsupport (cpx (factors s a p q j i) r) ⊆ closedBall (0:Plane) (radiusMid s) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! he
  have h : cut s =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds he)] with y hy
    exact cut_zero (le_of_lt hy)
  have ho : outer s a =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [h] with y hy
    rw [outer_eq,hy,zero_mul]
  apply hx
  cases i <;> simp [cpx,factors,ho.eq_of_nhds,h.fderiv_eq,ho.fderiv_eq]

def combined (D E B : ℝ) :=
  max (2^3*(D*E)+2^4*(D*E)) (2^3*((2^4*(D*E))*B))

theorem factor_budget (hd : Budget s 4 (cut s) D) (he : Budget s 4 (base a) E)
    (hp : SlopeControl s p B) (hq : SlopeControl s q B) (j : Fin 2)
    (i : PartE) (r : EndsE) :
    Budget s 3 (factors s a p q j i r) (combined D E B) := by
  have ho : Budget s 4 (outer s a) (2^4*(D*E)) := by
    rw [show outer s a = fun x => cut s x*base a x from funext (outer_eq s a)]
    exact hd.mul he
  cases i
  · exact (((hd.derivative j).mul he.lower).add (ho.derivative j)).weaken (le_max_left _ _)
  · exact (ho.lower.mul (hp.budget j r)).weaken (le_max_right _ _)
  exact (ho.lower.mul (hq.budget j r)).weaken (le_max_right _ _)

theorem geometric_factors (hd : Budget s 4 (cut s) D) (he : Budget s 4 (base a) E)
    (hp : SlopeControl s p B) (hq : SlopeControl s q B) (j : Fin 2) (i : PartE) :
    CompactJets s (factors s a p q j i) (‖Complex.ofRealCLM‖*combined D E B) := by
  have h := factor_budget hd he hp hq j i
  refine ⟨?_,fun r => Complex.ofRealCLM.contDiff.comp (h r).smooth,
    supported_factors s a p q j i,?_⟩
  · have ho : Measurable (outer s a) := by
      rw [show outer s a = fun x => cut s x*base a x from funext (outer_eq s a)]
      exact (hd.mul he).smooth.continuous.measurable
    cases i
    · exact (factor_budget hd he hp hq j .value (0,0)).smooth.continuous.measurable.comp
        measurable_snd
    · exact (ho.comp measurable_snd).mul (hp.meas j)
    exact (ho.comp measurable_snd).mul (hq.meas j)
  intro r m hm x hx
  refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left ((h r).smooth.contDiffAt (x:=x))
    (n:=m) (by exact_mod_cast hm)).trans ?_
  exact mul_le_mul_of_nonneg_left ((h r).jets m hm x hx) (norm_nonneg _)

theorem uniform_factors (s : Survey) {S : Set Medium} (hs : SimpleFamily S)
    (hne : S.Nonempty) (hb : 0 ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ S, ∀ p q : Slopes, SlopeControl s p B → SlopeControl s q B →
      ∀ j i, CompactJets s (factors s a p q j i) L := by
  obtain ⟨c,U,R,hc,hu,hr,h⟩ := P1S5Prior.regular_prior hs hne
  obtain ⟨E,he,hE⟩ := uniform_base s hc hu hr
  obtain ⟨D,hd,hD⟩ := real_fixed (cut_smooth s) (radiusMid s)
  have hk : Budget s 4 (cut s) D := ⟨cut_smooth s,hd,hD⟩
  refine ⟨‖Complex.ofRealCLM‖*combined D E B,by unfold combined; positivity,?_⟩
  intro a ha p q hp hq
  exact geometric_factors hk (hE a (h a ha)) hp hq

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
