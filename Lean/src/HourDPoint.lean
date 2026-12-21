import HourDAverage

/-! Recover the actual normalized angular row by testing every unit
angular input. Both rows are paired with the same physical column.
The outer truncation of the adjoint test drops out because the column
is already supported on the physical disk. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.P1S4Mean (unitArea unit_pos)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Bounds)
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient inner_norm)
open Helmholtz.Direct.Cut (synthesisValue)
open Helmholtz.HourD (Operators ClassicalFacts PhysicalCuts BoundedCuts coarse_field)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Paper.SmoothRows (weighted)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure fixedOp fixedRow)
open Helmholtz.P1S4Rows (series)

variable {Y : Radial.Profile} {D : Operators} {G : Set (Plane → ℝ)}
  {m : Plane → ℝ} {B : Symbol} {a b d S M J P A F h k k₀ E : ℝ}

def columnError (w : Weights m) (D : Operators) (B : Symbol) (h k : ℝ)
    (g : CircleL2) (x : Plane) : ℂ :=
  (Real.sqrt (m x):ℂ)*synthesisValue (D.U m k) g x -
    inner ℂ (fixedRow B h x) (w.T (D.V m k g))

def columnRemainder (w : Weights m) (D : Operators) (B : Symbol) (h k : ℝ)
    (g : CircleL2) : Signal :=
  let f := w.T (D.V m k g)
  restrictDisk 3 (f - fixedOp B h f)

theorem error_ae (hc : PhysicalCuts D G S) (hs : 4 ≤ S) (hm : m ∈ G) (hk : 0 < k)
    (hp : Pure B) (hh : 0 < h) (w : Weights m) (g : CircleL2) :
    ∀ᵐ x : Plane, x ∈ ball 3 → columnRemainder w D B h k g x = columnError w D B h k g x := by
  let f := w.T (D.V m k g)
  filter_upwards [restrictDisk_ae 3 (f - fixedOp B h f),Lp.coeFn_sub f (fixedOp B h f),
    (hp.realizes hh).acts f, w.root (D.V m k g),hc.cut _ hm k hk g]
    with x hx hy hz hw hv hball
  have hs' : x ∈ ball S := mem_ball.mpr (by linarith [mem_ball.mp hball])
  change restrictDisk 3 (f - fixedOp B h f) x = _
  change f x = _ at hw
  rw [hx,indicator_of_mem hball,hy,Pi.sub_apply,hw,hv,indicator_of_mem hs',hz]
  rfl

theorem error_pair (hc : PhysicalCuts D G S) (hm : m ∈ G) (hk : 0 < Real.sqrt E/h)
    (w : Weights m) (B : Symbol) (g : CircleL2) (x : Plane) :
    inner ℂ (weighted m (D.r m (Real.sqrt E/h)) x - observed w h (D.V m) S B E x) g =
      ((2*π:ℝ):ℂ) * columnError w D B h (Real.sqrt E/h) g x := by
  let k := Real.sqrt E/h
  have hpair : inner ℂ (compactRow S B h x) (w.T (D.V m k g)) =
      inner ℂ (fixedRow B h x) (w.T (D.V m k g)) := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [restrictDisk_ae S (fixedRow B h x),hc.cut _ hm k hk g,
      w.root (D.V m k g)] with y hy hv hw
    by_cases hz : y ∈ ball S <;> simp [compactRow,hy,hw,hv,hz]
  erw [inner_sub_left,weighted,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
    angle_value (hc.angular m hm _ hk x),observed,traceRow,inner_smul_left,Complex.conj_ofReal,
    adjoint_inner_left,spatial_symmetric w.root,hpair,columnError]
  ring

theorem error_modulus (c : ClassicalFacts Y) (hc : PhysicalCuts D G S)
    (hb : BoundedCuts D G S k₀ J) (hs : 4 ≤ S) (hd : 0 < d)
    (grad : PoissonGradient P) (hp : 0 ≤ P) (hB : Pure B)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (b : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ m ∈ G, Eligible d m → Bounds m M →
      ∀ w : Weights m, ‖w.T‖ ≤ F → ∀ h k : ℝ, 0 < h → h ≤ 1 → 1 ≤ k →
      k₀ ≤ k → h*k ≤ b → ∀ (g : CircleL2) (x y : Plane), ‖y-x‖ ≤ 1/2 →
      ‖columnError w D B h k g y - columnError w D B h k g x‖ ≤ L/h^4*‖y-x‖*‖g‖ := by
  obtain ⟨C,hC,h⟩ := coarse_field c (show 3/2 < S by linarith) hc hb hd hM
  obtain ⟨A,R,ht⟩ := P1S4Actual.budget hB.smooth hB.compact
  let K := (2*π*R+1)*A*R*Real.sqrt unitArea
  have hK : 0 ≤ K := by
    have := ht.pos
    have := ht.radius
    unfold K
    positivity
  have hJ := hb.nonneg
  have hn : 0 ≤ roughCost P M C := by unfold roughCost; positivity
  refine ⟨roughCost P M C*b^4 + K*(F*J),by positivity,?_⟩
  intro m hm he hmb w hw s k hs' hu hk hk' hks g x y hy
  have hq := zero_lt_one.trans_le hk
  let f := w.T (D.V m k g)
  let u := synthesisValue (D.U m k) g
  have hu' (z : Plane) : ‖u z‖ ≤ C*‖g‖*k^2 :=
    (h m hm he hmb k hk hk' g z).trans_eq (by ring)
  have hf : ‖f‖ ≤ F*(J*‖g‖) :=
    (w.T.le_opNorm _).trans (mul_le_mul hw
      (((D.V m k).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hb.synthesis m hm k hk').trans (div_le_self hJ (Real.one_le_sqrt.mpr hk)))
        (norm_nonneg _))) (norm_nonneg _) hF)
  have hcomp : ‖inner ℂ (fixedRow B s y) f-inner ℂ (fixedRow B s x) f‖ ≤
      K/s^4*‖y-x‖*(F*(J*‖g‖)) := by
    rw [hB.pairs hs',hB.pairs hs']
    have h₂ := ht.compare hs' hu f y x
    rw [dist_eq_norm] at h₂
    have hs₄ : s^4 ≤ s^2 := by
      rw [show (4:ℕ) = 2+2 by decide,pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hs'.le hu)
    exact h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hK (by positivity) hs₄) (norm_nonneg _))
      hf (norm_nonneg _) (by positivity))
  obtain ⟨hc',he',_⟩ := hc.total m hm k hq g
  have hroot := root_field grad hp hmb he.1 (by positivity : 0 ≤ C*‖g‖)
    hk hc' he' hu' hy
  have hb' := (mul_pos hs' hq).trans_le hks
  have hk₄ : k^4 ≤ b^4/s^4 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hq.le ((le_div_iff₀' hs').mpr hks) _
  have hroot' := hroot.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk₄ (by unfold roughCost; positivity)) (norm_nonneg _))
  rw [columnError,columnError,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hroot' hcomp).trans_eq (by
    unfold roughCost; ring))

theorem point_lift (c : ClassicalFacts Y) (hc : PhysicalCuts D G S)
    (hb : BoundedCuts D G S k₀ J) (hs : 4 ≤ S) (hd : 0 < d)
    (grad : PoissonGradient P) (hp : 0 ≤ P) (hB : Pure B)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hA : 0 ≤ A) (b : ℝ) (n : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ m ∈ G, Eligible d m → Bounds m M →
      ∀ w : Weights m, ‖w.T‖ ≤ F → ∀ h E : ℝ, 0 < h → h ≤ 1/2 →
      1 ≤ Real.sqrt E/h → k₀ ≤ Real.sqrt E/h → h*(Real.sqrt E/h) ≤ b →
      (∀ g : CircleL2, ‖columnRemainder w D B h (Real.sqrt E/h) g‖ ≤
        A*h^(2*n+4)*‖g‖) →
      ∀ x : Plane, ‖x‖ ≤ 2 →
        ‖weighted m (D.r m (Real.sqrt E/h)) x - observed w h (D.V m) S B E x‖ ≤ Z*h^n := by
  obtain ⟨L,hL,hl⟩ := error_modulus c hc hb hs hd grad hp hB hM hF b
  refine ⟨2*π*(L+A/Real.sqrt unitArea),by positivity,?_⟩
  intro m hm he hm' w hw s E hh hu hk hk' hb' hcol x hx
  apply inner_norm (by positivity)
  intro g
  have hq := zero_lt_one.trans_le hk
  have h := lift_local n hh hu hx hL (norm_nonneg g) hA
    (error_ae hc hs hm hq hB hh w g)
    (hl m hm he hm' w hw s _ hh (by linarith) hk hk' hb' g x) (hcol g)
  rw [error_pair hc hm hq,norm_mul,Complex.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*π)).trans_eq (by ring)

#print axioms error_ae
#print axioms error_pair
#print axioms error_modulus
#print axioms point_lift
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
