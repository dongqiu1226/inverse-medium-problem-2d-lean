import NextB2Symbols

/-! Uniform multiplier constants for the actual a priori family.
All media share the inner and outer cutoff radii and one threshold
for the normal-source estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Symbol (Symbol Regular fourth)
open Helmholtz.P1S5Polar (Coeffs)
open MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 2200000

variable {s : Survey} {a : Medium} {S : Set Medium} {c U R B C : ℝ}

def rootValue (t : ℝ) := Real.sqrt (Real.sqrt t)
def alpha (t : ℝ) := (rootValue t:ℂ)
def beta (t : ℝ) := (((rootValue t)⁻¹:ℝ):ℂ)
def gamma (t : ℝ) := (((rootValue t)^2/(4*π):ℝ):ℂ)

theorem value_smooth (hc : 0 < c) : ContDiffOn ℝ 4 rootValue (Icc c U) := by
  have h : ContDiffOn ℝ 4 (fun t : ℝ => Real.sqrt t) (Icc c U) :=
    contDiffOn_id.sqrt (fun _ ht => (hc.trans_le ht.1).ne')
  exact h.sqrt (fun _ ht => (Real.sqrt_pos.mpr (hc.trans_le ht.1)).ne')

theorem alpha_smooth (hc : 0 < c) : ContDiffOn ℝ 4 alpha (Icc c U) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (value_smooth hc)

theorem beta_smooth (hc : 0 < c) : ContDiffOn ℝ 4 beta (Icc c U) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn ((value_smooth hc).inv
    (fun _ ht => (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hc.trans_le ht.1))).ne'))

theorem gamma_smooth (hc : 0 < c) : ContDiffOn ℝ 4 gamma (Icc c U) := by
  have h : ContDiffOn ℝ 4 (fun t => (rootValue t)^2/(4*π)) (Icc c U) := by
    simp_rw [div_eq_mul_inv]
    exact ((value_smooth hc).pow 2).mul contDiffOn_const
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h

theorem cut_sq_support (s : Survey) :
    tsupport (fun x => cut s x^2) ⊆ closedBall (0:Plane) (radiusMid s) := by
  refine Set.Subset.trans (closure_mono ?_) (cut_support s)
  intro x hx he
  exact hx (by simp [he])

theorem uniform_symbols (s : Survey) (hc : 0 < c) (hu : c < U) (hb : 1 ≤ B) :
    ∃ D, 0 ≤ D ∧ ∀ n, Regular c U B n → Symbols s n D := by
  obtain ⟨L,hL,hl⟩ := uniform_mixed hc hu hb ((cut_smooth s).pow 2)
    (cut_sq_support s) (alpha_smooth hc)
  obtain ⟨P,hP,hp⟩ := uniform_mixed hc hu hb (cut_smooth s) (cut_support s) (beta_smooth hc)
  obtain ⟨Q,hQ,hq⟩ := uniform_mixed hc hu hb (cut_smooth s) (cut_support s) (gamma_smooth hc)
  refine ⟨L+P+Q,by positivity,?_⟩
  intro n hn
  have h₁ : reciprocal s n = mixedSymbol (fun x => cut s x^2) alpha n := by
    funext x
    rw [reciprocal,mixedSymbol,Complex.ofReal_mul]
    rfl
  have h₂ : sigma s n = mixedSymbol (cut s) beta n := by
    funext x
    rw [sigma,mixedSymbol,Complex.ofReal_mul]
    rfl
  have h₃ : outerC s n = mixedSymbol (cut s) gamma n := by
    funext x
    rw [outerC,outer,mixedSymbol,mul_div_assoc,Complex.ofReal_mul]
    rfl
  exact ⟨by rw [h₁]; exact symbol_grow (hl n hn) (by linarith),
    by rw [h₂]; exact symbol_grow (hp n hn) (by linarith),
    by rw [h₃]; exact symbol_grow (hq n hn) (by linarith)⟩

theorem out_cont (s : Survey) (a : Medium) : Continuous (weightOut s a) := by
  have h := (cut_smooth s).continuous
  exact h.mul ((h.mul (a.cont.sqrt.sqrt.pow 2)).div_const _)

theorem out_support (s : Survey) (a : Medium) :
    tsupport (weightOut s a) ⊆ ball (0:Plane) s.D := by
  refine Set.Subset.trans (closure_mono ?_) ((cut_support s).trans
    (closedBall_subset_ball (mid_lt s)))
  intro x hx he
  exact hx (by simp [weightOut,he])

theorem out_bound (s : Survey) (ha : Regular c U B a) (x : Plane) :
    |weightOut s a x| ≤ Real.sqrt U/(4*π) := by
  have hx := cut_nonneg s x
  have hp := fourth_positive a x
  have hf : (fourth a x)^2 = Real.sqrt (a.n x) := Real.sq_sqrt (Real.sqrt_nonneg _)
  rw [weightOut,outer,abs_of_nonneg (by positivity),hf,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (mul_le_of_le_one_left (by positivity) (cut_le _ _)).trans
    ((mul_le_of_le_one_left (by positivity) (cut_le _ _)).trans
      (Real.sqrt_le_sqrt (ha.2.1 x).2))

def makeWeight (s : Survey) (ha : Regular c U B a) (hC : Real.sqrt U/(4*π) ≤ C) :
    WeightE s C :=
  ⟨weightOut s a,out_cont _ _,out_support _ _,fun x => (out_bound s ha x).trans hC⟩

theorem normal_uniform (s : Survey) (hs : SimpleFamily S) (hne : S.Nonempty)
    (hR : s.D ≤ R) (hc : 0 < c)
    (hg : ∀ a ∈ S, ∃ g : Coeffs, g.OnDisk R c B ∧ FullIdentityE s a g) :
    ∃ K, 0 < K ∧ ∀ C ≥ K, ∀ a ∈ S,
      ∃ W : WeightE s C, W.W = weightOut s a ∧ NormalRegularityE s a S C W.W := by
  obtain ⟨c₀,U,B₀,hc₀,hU,hB,h⟩ := P1S5Prior.regular_prior hs hne
  obtain ⟨D,hD,hd⟩ := uniform_symbols s hc₀ hU hB
  obtain ⟨K,hK,hk⟩ := normal_family s S hR hc hD (fun a ha => hd a (h a ha)) hg
  refine ⟨max K (Real.sqrt U/(4*π)),hK.trans_le (le_max_left _ _),?_⟩
  intro C hC a ha
  exact ⟨makeWeight s (h a ha) ((le_max_right _ _).trans hC),rfl,
    hk C ((le_max_left _ _).trans hC) a ha⟩

end Helmholtz.Simple.Upper.HalfOrder
end
