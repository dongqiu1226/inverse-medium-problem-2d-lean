import NextA3Keep
import WFA3Pieces
import ScCompactSchur
import ScFilterBump

/-! Partition the incoming slots only. The spatial support of every cell
is contained in that of the original trimmed symbol, including boundary
points, so no new observation area appears in the Schur estimate. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter
open scoped Real Topology ContDiff InnerProduct
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.Nontrapping.EscapeGraph (integralRep)
open Helmholtz.P1S4Actual (Pure near physical integralOp two)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.WFA3 (Pieces row_sum)
open LongChain (Op)

def Inside (ρ : ℝ) (e : Symbol) := ∀ x ∈ footprint e, ‖x‖ ≤ ρ

variable {b b' e e' : Symbol} {h ρ s T : ℝ} {l : Plane → ℝ}
  {m n : ℝ → Plane → ℝ} {χ «ω» α a : ℝ → ℝ}

theorem trim_inside (hl : ∀ x, ρ ≤ ‖x‖ → l x = 0) (e : Symbol) :
    Inside ρ (trim l e) := by
  rintro _ ⟨z,hz,rfl⟩
  have ht : tsupport (Function.uncurry (trim l e)) ⊆ {z : Plane × Plane | ‖z.1‖ ≤ ρ} := by
    apply closure_minimal _ (isClosed_le continuous_fst.norm continuous_const)
    intro p hp
    by_contra hn
    have hu : ρ ≤ ‖p.1‖ := le_of_not_ge hn
    exact hp (by simp [Function.uncurry,trim,hl _ hu])
  exact ht hz

theorem cells (he : Pure e) (hρ : Inside ρ e) (hs : 0 < s) :
    ∃ E : Pieces e s, ∀ i, Inside ρ (E.part i) := by
  obtain ⟨j,x,a,hx,ha,ht,hu⟩ := P1S4Test.finite_partition he.compact.isCompact hs
  let f := fun i (u ξ : Plane) => e u ξ * a i (u,ξ)
  have hp (i) : Pure (f i) := ⟨he.smooth.mul (ha i),he.compact.mul_right⟩
  have hn (i) : near (f i) (x i) s := by
    have hi : tsupport (Function.uncurry (f i)) ⊆ Metric.closedBall (x i) s := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro z hz
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (ht i z (right_ne_zero_of_mul (show e z.1 z.2 * a i z ≠ 0 from hz))).le
    exact fun z hz => Metric.mem_closedBall.mp (hi hz)
  have heq (u ξ) : e u ξ = ∑ i, f i u ξ := by
    unfold f
    rw [← Finset.mul_sum]
    by_cases h : e u ξ = 0
    · rw [h,zero_mul]
    rw [hu (u,ξ) (subset_tsupport _ h),mul_one]
  refine ⟨⟨j,x,f,hx,hp,hn,heq⟩,?_⟩
  rintro i _ ⟨p,hp',rfl⟩
  exact hρ p.1 ⟨p,tsupport_mul_subset_left (f:=Function.uncurry e) (g:=a i) hp',rfl⟩

def partK (m n : ℝ → Plane → ℝ) (b b' e e' : Symbol) (χ a : ℝ → ℝ) (T h : ℝ) :=
  piece h T a (fieldKernel m b e χ h) (fieldKernel n b' e' χ h)

def partOp (m n : ℝ → Plane → ℝ) (b b' e e' : Symbol) (χ a : ℝ → ℝ) :=
  integralOp (two m n b b' e e' χ (cyclic a))

theorem part_zero (hh : 0 < h) (hb : Pure b) (he : Pure e) {x y : Plane}
    (hm : x ∉ footprint b ∨ y ∉ footprint e)
    (m n : ℝ → Plane → ℝ) (b' e' : Symbol) (χ a : ℝ → ℝ) (T : ℝ) :
    partK m n b b' e e' χ a T h x y = 0 := by
  have hw (t) : fieldKernel m b e χ h t x y = 0 := by
    rcases hm with hx|hy
    · simp [fieldKernel,P1S4Actual.physical,P1S4Embed.kernel,hb.fixed_zero hh hx]
    simp [fieldKernel,P1S4Actual.physical,P1S4Embed.kernel,he.fixed_zero hh hy]
  simp [partK,piece,pieceIntegrand,hw]

theorem part_support (hh : 0 < h) (hb : Pure b) (he : Pure e)
    (hbx : Inside ρ b) (hey : Inside ρ e)
    (m n : ℝ → Plane → ℝ) (b' e' : Symbol) (χ a : ℝ → ℝ) (T : ℝ) :
    supportedPair (Metric.closedBall 0 ρ) (partK m n b b' e e' χ a T h) := by
  intro x y hxy
  refine part_zero hh hb he ?_ m n b' e' χ a T
  rcases hxy with hx|hy
  · exact Or.inl fun h => hx (by simpa [Metric.mem_closedBall] using hbx x h)
  exact Or.inr fun h => hy (by simpa [Metric.mem_closedBall] using hey y h)

theorem field_sum (he : Pure e) (E : Pieces e s) (hh : 0 < h) (m : ℝ → Plane → ℝ)
    (b : Symbol) (χ : ℝ → ℝ) (t : ℝ) (x y : Plane) :
    fieldKernel m b e χ h t x y = ∑ i, fieldKernel m b (E.part i) χ h t x y := by
  unfold fieldKernel P1S4Actual.physical P1S4Embed.kernel
  rw [row_sum he E hh,map_sum,inner_sum]

theorem part_sum (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Pure b) (hb' : Pure b') (he : Pure e) (he' : Pure e')
    (E : Pieces e s) (F : Pieces e' s) (ha : Continuous a) (T : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, partK m n b b' e e' χ a T h x y =
      ∑ ij : Fin E.size × Fin F.size,
        partK m n b b' (E.part ij.1) (F.part ij.2) χ a T h x y := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_all.mpr fun i => mixed_joint hm hb (E.pure i) H,
    eventually_all.mpr fun j => mixed_joint hn hb' (F.pure j) H] with h hh hu hv x y
  unfold partK piece
  rw [← integral_finsetSum (μ := volume.restrict (Icc (-T) T))
    (f := fun ij : Fin E.size × Fin F.size => pieceIntegrand h a
      (fieldKernel m b (E.part ij.1) χ h) (fieldKernel n b' (F.part ij.2) χ h) x y)
    Finset.univ (fun ij _ => piece_integrable h T ha (hu ij.1) (hv ij.2) x y)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [pieceIntegrand,field_sum he E hh m b χ t x y,field_sum he' F hh n b' χ (-t) x y,
    Fintype.sum_prod_type]
  simp only [Finset.mul_sum,Finset.sum_mul] <;> exact Finset.sum_comm

theorem sum_rep {ι : Type*} (u : Finset ι) {A : ι → Op} {K : ι → Plane → Plane → ℂ}
    (ha : ∀ i, integralRep (A i) (K i)) :
    integralRep (∑ i ∈ u, A i) (fun x y => ∑ i ∈ u, K i x y) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    intro f
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
    simp [hx]
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    intro f
    filter_upwards [ha i f,ih f,Lp.coeFn_add (A i f) ((∑ j ∈ u, A j) f)] with x h₁ h₂ hx
    simp only [add_mul]
    refine ⟨h₁.1.add h₂.1,?_⟩
    rw [ContinuousLinearMap.add_apply,hx,Pi.add_apply,h₁.2,h₂.2,integral_add h₁.1 h₂.1]

theorem rep_unique {A B : Op} {K : Plane → Plane → ℂ} (ha : integralRep A K)
    (hb : integralRep B K) : A = B := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [ha f,hb f] with x hx hy
  exact hx.2.trans hy.2.symm

theorem op_sum (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Pure b) (hb' : Pure b') (he : Pure e) (he' : Pure e')
    (E : Pieces e s) (F : Pieces e' s) (ha : ContDiff ℝ 1 a)
    (hs : ∀ t, a t ≠ 0 → |t| ≤ T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), partOp m n b b' e e' χ a h =
      ∑ ij : Fin E.size × Fin F.size,
        partOp m n b b' (E.part ij.1) (F.part ij.2) χ a h := by
  filter_upwards [part_sum hm hn H hb hb' he he' E F ha.continuous T,
    short_action hm hn H hb hb' he he' ha hs,
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      short_action hm hn H hb hb' (E.pure i) (F.pure j) ha hs] with h heq h₁ h₂
  have hk : integralRep (partOp m n b b' e e' χ a h) (partK m n b b' e e' χ a T h) := h₁
  rw [show partK m n b b' e e' χ a T h =
    fun x y => ∑ ij : Fin E.size × Fin F.size,
      partK m n b b' (E.part ij.1) (F.part ij.2) χ a T h x y from funext fun x => funext (heq x)] at hk
  exact rep_unique hk (sum_rep Finset.univ
    (K:=fun ij : Fin E.size × Fin F.size =>
      partK m n b b' (E.part ij.1) (F.part ij.2) χ a T h)
    (fun ij => h₂ ij.1 ij.2))

end Helmholtz.Nontrapping.ShellGain.Late
end
