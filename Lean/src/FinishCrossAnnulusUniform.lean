import FinishCrossAnnulusAverage

/-! §4.8 (C). Pass through arbitrary scale-dependent selectors on
each chart. Only after this passage do we use interior interpolation.
Both the small parameter and the decay constants are then uniform in
the two coefficients, the patch and the two weights. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late.LongJets
open Set Filter MeasureTheory Causal Elliptic LongChain
open scoped Topology ContDiff Real
open Helmholtz.Data (Medium)
open Helmholtz.Interfaces (Pair)
open Helmholtz.Main.Evaluation (Homogeneous Interior)
open Helmholtz.HourD (Operators)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Physics)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 3200000

variable {S : Set Medium} {G G' : Set Arc.Coeff} {c u τ T a b S₀ K k₀ d γ C : ℝ}
    {χ «ω» α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {Y : Radial.Profile} {l : Plane → ℝ}

variable (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N)

abbrev Cases (h : ℝ) :=
  Σ i : Subtype (nearClass S p.δ), Weights (Arc.leftAt μ i h) ×
      Weights (Arc.rightAt μ i h) × Fin N

def actual (D : Operators) (S₀ a b : ℝ) («ω» α : ℝ → ℝ) (l : Plane → ℝ)
    (h : ℝ) (s : Cases p h) : Interfaces.Pair → ℂ :=
  Function.uncurry (exactLongK D S₀ a b (Arc.leftAt μ s.1) (Arc.rightAt μ s.1)
    (p.B s.2.2.2) χ «ω» α l h s.2.1 s.2.2.1)

theorem uniform (e : Interior) (q : Homogeneous) (P : Physics Y G' D S₀ k₀ K d)
    (hs : 5 ≤ S₀) (H : TimeGap.Band χ «ω» a b T)
    (fl : Arc.FlightData S G G' μ d)
    (hl : plateau l (21/16) (23/16)) (ha : ContDiff ℝ 1 α) :
    Polynomial (actual p D S₀ a b «ω» α l) := by
  intro j
  let Q := fun (_ : Fin M) (i : Subtype (nearClass S p.δ)) (h A : ℝ) (_ : ℕ) =>
    ∀ (w : Weights (Arc.leftAt μ i h)) (z : Weights (Arc.rightAt μ i h)) (r : Fin N),
      Price j A h (actual p D S₀ a b «ω» α l h ⟨i,w,z,r⟩)
  have hb : ∀ g, ∀ σ : ℝ → p.At g, ∃ L : ℝ, ∀ k : ℕ,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A : ℝ, L ≤ A → Q g (σ h).val h A k := by
    intro g σ
    obtain ⟨⟨m₀⟩,⟨n₀⟩⟩ := p.moving fl σ
    choose V hV hv using fun r => exact_price e q P hs H m₀ n₀ (Early.fits p hs r).1 hl ha j
    obtain ⟨A,_,hA⟩ := Arc.common_large V
    refine ⟨A,?_⟩
    intro k
    filter_upwards [eventually_all.mpr hv,self_mem_nhdsWithin] with h ht hh L hL w z r
    have hp : 0 < h := hh
    have hr := ht r w z
    -- Both paths have the same medium at this frequency.  Expand the
    -- selected kernel only to its resolvent argument, before taking jets.
    have hfixed : actual p D S₀ a b «ω» α l h ⟨(σ h).val,w,z,r⟩ =
        Function.uncurry (exactLongK D S₀ a b
          (fun t => Arc.leftAt μ (p.chooseAt σ t) t)
          (fun t => Arc.rightAt μ (p.chooseAt σ t) t) (p.B r) χ «ω» α l h w z) := by
      funext x
      simp only [actual, Function.uncurry, exactLongK, Early.restrictedKernel,
        P1ShortJoin.integrated, P1S4Actual.restricted, P1S4Short.cut, P1S4Actual.twist,
        P1S4Actual.core, Arc.Plan.chooseAt]
    rw [hfixed]
    exact ⟨hr.1,fun x => (hr.2 x).trans (mul_le_mul_of_nonneg_right
      ((hA r).trans hL) (by positivity))⟩
  obtain ⟨A,hA,hu⟩ := common_cost (Q:=fun i => Q (p.code i) i) (Arc.split_indices p.code Q hb)
  refine ⟨2*j+12,A,by omega,hA,?_⟩
  filter_upwards [hu 0] with h hh s
  exact hh s.1 s.2.1 s.2.2.1 s.2.2.2

def Rapid (D : Operators) (S₀ a b : ℝ) («ω» α : ℝ → ℝ) (l : Plane → ℝ) (γ₀ : ℝ) :=
  ∀ j : ℕ, ∀ r : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Subtype (nearClass S p.δ),
    ∀ (w : Weights (Arc.leftAt μ i h)) (z : Weights (Arc.rightAt μ i h)) (q : Fin N),
    let F := p.gauge (p.code i)
    let f := Function.uncurry (exactLongK D S₀ a b (Arc.leftAt μ i) (Arc.rightAt μ i)
      (p.B q) χ «ω» α l h w z)
    ContDiff ℝ j f ∧ ∀ x y, F y < F x + 2*γ₀ →
      ‖iteratedFDeriv ℝ j f (x,y)‖ ≤ h^r

theorem rapid (hw : Polynomial (actual p D S₀ a b «ω» α l)) (hg : 0 < γ)
    (H : ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i,
      spectralStep p D S₀ a b «ω» α l γ (p.code i) i h C k) :
    Rapid p D S₀ a b «ω» α l (γ/2) := by
  let R (h : ℝ) (s : Cases p h) :=
    let F := p.gauge (p.code s.1)
    {y : Interfaces.Pair | 2 < ‖y.1‖ ∨ 2 < ‖y.2‖ ∨ F y.2 < F y.1 + 2*γ}
  have hz (k : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s : Cases p h, ∀ x ∈ R h s,
      ‖actual p D S₀ a b «ω» α l h s x‖ ≤ h^k := by
    filter_upwards [H k,self_mem_nhdsWithin] with h hh hp s x hx
    have hp' : 0 < h := hp
    have hu := ((hh s.1).2.2 s.2.1 s.2.2.1 s.2.2.2).2
    rcases hx with hx|hx|hx
    · rw [actual,Function.uncurry,hu.support _ _ (Or.inl hx),norm_zero]
      positivity
    · rw [actual,Function.uncurry,hu.support _ _ (Or.inr hx),norm_zero]
      positivity
    exact hu.ordered _ _ hx
  obtain ⟨ρ,hρ,hmargin⟩ := safe_margin p.gauge (fun g => (p.z.item g).cont) hg
  intro j r
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨A,hA,ha⟩ := hw.interior (R:=R) hz j (n+1) hρ
  obtain ⟨_,_,_,_,hd⟩ := hw j
  filter_upwards [ha,hd,small_cost A,small_schur] with h hb hc hs hu i w z q
  let s : Cases p h := ⟨i,w,z,q⟩
  refine ⟨(hc s).1,?_⟩
  intro x y hxy
  have hy : p.gauge (p.code i) y < p.gauge (p.code i) x + γ := by
    simpa only [show (2:ℝ)*(γ/2) = γ by ring] using hxy
  have he := hb s (x,y) (hmargin (p.code i) (x,y) hy)
  refine he.trans ((absorb_order hu.1 hs n).trans ?_)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.1 hn.le

theorem narrower (hg : 0 < γ) {h : ℝ} {k : ℕ} {i : Subtype (nearClass S p.δ)}
    (hi : spectralStep p D S₀ a b «ω» α l γ (p.code i) i h C k) :
    spectralStep p D S₀ a b «ω» α l (γ/2) (p.code i) i h C k := by
  refine ⟨hi.1,hi.2.1,?_⟩
  intro w z q
  obtain ⟨he,ht⟩ := hi.2.2 w z q
  refine ⟨he,ht.action,ht.measurable,ht.support,ht.bounded,?_,ht.annular⟩
  intro x y hy
  exact ht.ordered x y (hy.trans_le (add_le_add le_rfl (by linarith)))

#print axioms uniform
#print axioms rapid
#print axioms narrower
end Helmholtz.Nontrapping.ShellGain.Late.LongJets
end
