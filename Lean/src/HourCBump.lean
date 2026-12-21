import HourCOrderBase

/-!
Globalization of the separated chart. Use a genuinely compact
four-dimensional bump, identically zero on a neighbourhood of the
artificial boundary. All its mixed derivatives have the same compact
support and may be differentiated in either frequency direction.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin Optics select)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p l m : ℕ} {h : LensData r p} {δ c : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)} {A : Op ℂ LocalOp}
    {M : Model ℂ} {bg : M.Background} {hc : 0 < c}
    {T U : Operators J Directions X} {v u : Window J → X}

def splitCoordinates (y : ℂ × ℂ) : Space := (baseAt y.1 y.2.re,y.2.im)

def joinCoordinates (x : Space) : ℂ × ℂ :=
  (position x.1,(x.1 2:ℂ)+(x.2:ℂ)*Complex.I)

theorem split_join (x : Space) : splitCoordinates (joinCoordinates x) = x := by
  simp [splitCoordinates,joinCoordinates,base_position]

theorem join_split (y : ℂ × ℂ) : joinCoordinates (splitCoordinates y) = y := by
  apply Prod.ext
  · exact position_base y.1 y.2.re
  apply Complex.ext <;> simp [splitCoordinates,joinCoordinates,baseAt]

theorem split_smooth : ContDiff ℝ ∞ splitCoordinates :=
  base_smooth.prodMk (Complex.imCLM.contDiff.comp contDiff_snd)

theorem join_smooth : ContDiff ℝ ∞ joinCoordinates := by
  have H (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => ((x.1 i:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun x : Space => x.1 i) by fun_prop)
  have h : ContDiff ℝ ∞ (fun x : Space => ((x.2:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact ((H 0).add ((H 1).mul contDiff_const)).prodMk ((H 2).add (h.mul contDiff_const))

def box : Set Space :=
  splitCoordinates '' (Metric.closedBall (0:ℂ) 1 ×ˢ momentumDisk)

theorem compact_box : IsCompact box :=
  ((isCompact_closedBall _ _).prod compact_momentum).image split_smooth.continuous

theorem inside_box (x : Space) :
    x ∈ box ↔ ‖(joinCoordinates x).1‖ ≤ 1 ∧ ‖(joinCoordinates x).2‖ ≤ 2 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [join_split]
    simpa only [mem_prod,momentumDisk,Metric.mem_closedBall,dist_zero_right] using hy
  intro hx
  refine ⟨joinCoordinates x,?_,split_join x⟩
  simpa only [mem_prod,momentumDisk,Metric.mem_closedBall,dist_zero_right] using hx

def CompactBump (c : ℝ) (b : Full) :=
  ContDiff ℝ ∞ b ∧ ∀ x : Space, x ∉ box ∨ x.2 ∉ zone c 3 → b =ᶠ[𝓝 x] (fun _ => 0)

def cap (hc : 0 < c) : Full := fun x =>
  ((RigidStrip.posCap (joinCoordinates x).1 * gate hc (joinCoordinates x).2 : ℝ) : ℂ)

theorem compact_cap (hc : 0 < c) : CompactBump c (cap hc) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp
    ((RigidStrip.posCap.contDiff.comp join_smooth.fst).mul ((gate_smooth hc).comp join_smooth.snd)),?_⟩
  intro x hx
  rcases hx with h|h
  · filter_upwards [compact_box.isClosed.isOpen_compl.mem_nhds h] with y hy
    have he : ¬ (‖(joinCoordinates y).1‖ ≤ 1 ∧ ‖(joinCoordinates y).2‖ ≤ 2) :=
      mt (inside_box y).mpr hy
    by_cases hz : ‖(joinCoordinates y).1‖ ≤ 1
    · have hp : 2 ≤ ‖(joinCoordinates y).2‖ := le_of_not_ge (fun k => he ⟨hz,k⟩)
      rw [cap,gate_support hc _ hp,mul_zero,Complex.ofReal_zero]
    rw [cap,RigidStrip.posCap.zero_of_le_dist
      (by rw [dist_zero_right]; exact le_of_not_ge hz),zero_mul,Complex.ofReal_zero]
  have hx' : (joinCoordinates x).2.im ∉ zone c 3 := by simpa [joinCoordinates] using h
  filter_upwards [join_smooth.continuous.snd.continuousAt.eventually (gate_dead hc hx')] with y hy
  rw [cap,hy,mul_zero,Complex.ofReal_zero]

variable {b : Full}

def directional (b : Full) (d : Space) : Full := fun x => fderiv ℝ b x d

theorem CompactBump.diff (hb : CompactBump c b) (d : Space) :
    CompactBump c (directional b d) := by
  refine ⟨(hb.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const,?_⟩
  intro x hx
  filter_upwards [eventually_eventually_nhds.mpr
    (show ∀ᶠ y in 𝓝 x, b y = 0 from hb.2 x hx)] with y hy
  have he : b =ᶠ[𝓝 y] (fun _ => 0) := hy
  rw [directional,he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]

def verticalJet (b : Full) : ℕ → Full
  | 0 => b
  | j+1 => directional (verticalJet b j) (0,1)

theorem CompactBump.vertical (hb : CompactBump c b) (j : ℕ) :
    CompactBump c (verticalJet b j) := by
  induction j with
  | zero => exact hb
  | succ j ih => exact ih.diff _

theorem vertical_jet (hb : CompactBump c b) (j : ℕ) (x : Base) :
    iteratedDeriv j (fun t => b (x,t)) = fun t => verticalJet b j (x,t) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero,verticalJet]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hs : HasDerivAt (fun y : ℝ => (x,y)) (0,1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    exact (((hb.vertical j).1.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t hs).deriv

theorem CompactBump.bound (hb : CompactBump c b) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Base, ∀ η : ℝ, ‖iteratedDeriv j (fun z => b (x,z)) η‖ ≤ C := by
  have hh := hb.vertical j
  obtain ⟨C,hC⟩ := compact_box.exists_bound_of_continuousOn hh.1.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x η
  rw [vertical_jet hb]
  by_cases hx : (x,η) ∈ box
  · exact (hC _ hx).trans (le_max_left _ _)
  dsimp only
  rw [(hh.2 (x,η) (Or.inl hx)).eq_of_nhds,norm_zero]
  exact le_max_right _ _

#print axioms compact_cap
#print axioms CompactBump.bound
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
