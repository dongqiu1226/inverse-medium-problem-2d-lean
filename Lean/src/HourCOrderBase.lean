import HourCOrderSum

/-!
The symbol of the actual half-amplitude is independent of frequency.
All position derivatives are bounded by compactness, uniformly over
the finitely many words at each order.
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

def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun i : Axis => (words n).image (List.cons i))

theorem word_mem {α : Word} {n : ℕ} (h : α.length ≤ n) : α ∈ words n := by
  induction n generalizing α with
  | zero =>
    cases α <;> simp_all [words]
  | succ n ih =>
    cases α with
    | nil => exact Finset.mem_insert_self _ _
    | cons a α =>
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨a,Finset.mem_univ _,Finset.mem_image.mpr ⟨α,ih ?_,rfl⟩⟩)
      exact Nat.le_of_succ_le_succ h

theorem position_line {x y : Base} (h : position x = position y) (a : Axis) (t : ℝ) :
    position (line x a t) = position (line y a t) := by
  have h₀ : x 0 = y 0 := by simpa [position] using congrArg Complex.re h
  have h₁ : x 1 = y 1 := by simpa [position] using congrArg Complex.im h
  simp [position,line,h₀,h₁]

variable {J l : ℕ} (M : Model ℂ)

def fullHalf : Full := fun x => (M.χ (position x.1):ℂ)/2

theorem half_lives : Lives (tsupport M.χ) (fullHalf M) := by
  constructor
  · have hs := M.sc
    have h₀ : ContDiff ℝ ∞ (fun x : Space => ((x.1 0:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun x : Space => x.1 0) by fun_prop)
    have h₁ : ContDiff ℝ ∞ (fun x : Space => ((x.1 1:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun x : Space => x.1 1) by fun_prop)
    have hp : ContDiff ℝ ∞ (fun x : Space => position x.1) := h₀.add (h₁.mul contDiff_const)
    exact (Complex.ofRealCLM.contDiff.comp (hs.comp hp)).div_const 2
  intro x hx
  have he : M.χ (position x.1) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  simp [fullHalf,he]

theorem mixed_half (α : Word) (x y : Space) (h : position x.1 = position y.1) :
    mixed (fullHalf M) α x = mixed (fullHalf M) α y := by
  induction α generalizing x y with
  | nil => simp only [mixed,fullHalf,h]
  | cons a α ih =>
    have he : (fun t : ℝ => mixed (fullHalf M) α (line x.1 a t,x.2)) =
        (fun t : ℝ => mixed (fullHalf M) α (line y.1 a t,y.2)) :=
      funext (fun t => ih _ _ (position_line h a t))
    have hx := mixed_line (half_lives M).1 a α x.1 x.2
    rw [he] at hx
    exact hx.unique (mixed_line (half_lives M).1 a α y.1 y.2)

theorem mixed_half_bound (α : Word) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space, ‖mixed (fullHalf M) α x‖ ≤ C := by
  have h : Continuous (fun z : ℂ => (baseAt z 0,(0:ℝ))) := by
    refine Continuous.prodMk ?_ continuous_const
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp [baseAt] <;> fun_prop
  obtain ⟨C,hC⟩ := M.cc.exists_bound_of_continuousOn
    (((mixed_smooth (half_lives M).1 α).continuous.comp h).continuousOn)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx : position x.1 ∈ tsupport M.χ
  · rw [mixed_half M α x (baseAt (position x.1) 0,0) (position_base _ _).symm]
    exact (hC _ hx).trans (le_max_left _ _)
  rw [mixed_vanish (isClosed_tsupport _) (half_lives M) α x hx,norm_zero]
  exact le_max_right _ _

theorem half_size : FullSize 0 (fun _ : Window J => fullHalf M) := by
  choose C hc hC using mixed_half_bound M
  intro t
  have hn : 0 ≤ ∑ α ∈ words t, C α := Finset.sum_nonneg (fun i _ => hc i)
  refine ⟨_,hn,0,?_⟩
  intro w _ α ha j _ x η
  have he : (fun y : ℝ => mixed (fullHalf M) α (x,y)) =
      (fun _ => mixed (fullHalf M) α (x,0)) := funext (fun _ => mixed_half M α _ _ rfl)
  rw [he,iteratedDeriv_const,RealWindow.weight,pow_zero,div_one,mul_one]
  split
  · exact (hC _ _).trans (Finset.single_le_sum (fun i _ => hc i) (word_mem ha))
  simpa using hn

theorem half_fixed : FixedSize (fullHalf M) := by
  intro α j
  obtain ⟨C,hC,h⟩ := mixed_half_bound M α
  refine ⟨C,?_⟩
  intro x η
  have he : (fun y : ℝ => mixed (fullHalf M) α (x,y)) =
      (fun _ => mixed (fullHalf M) α (x,0)) := funext (fun _ => mixed_half M α _ _ rfl)
  rw [he,iteratedDeriv_const]
  split
  · exact h _
  simpa using hC

variable {M} (bg : M.Background)

include bg in
theorem reads_half (w : Window J) : Reads w (multiply (halfEnvelope M)) (fullHalf M) := by
  intro ζ
  let g := fun z : ℂ => carrier w.k⁻¹ z ζ * ((M.χ z:ℂ)/2)
  have hg : ContDiff ℝ ∞ g := by
    have hs := M.sc
    have ht : ContDiff ℝ ∞ (fun z : ℂ => inner ℝ z ζ / w.k⁻¹) :=
      (contDiff_id.inner ℝ contDiff_const).div_const _
    have h₀ : ContDiff ℝ ∞ (fun z : ℂ => carrier w.k⁻¹ z ζ) :=
      ((Complex.ofRealCLM.contDiff.comp ht).mul contDiff_const).cexp
    exact h₀.mul ((Complex.ofRealCLM.contDiff.comp hs).div_const 2)
  have hs : ∀ z : ℂ, 4 < ‖z‖ → g z = 0 := by
    intro z hz
    have hx : z ∉ tsupport M.χ := fun h => by linarith [(bg.inside _ h).1]
    have he : M.χ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp [g,he]
  refine ⟨⟨⟨g,hg.continuous⟩,hg,hs⟩,?_,?_⟩
  · change _ = pointwise area (halfEnvelope M) (embed area (probe 1 w.k⁻¹ ζ))
    rw [pointwise_embed,insertTest]
    congr 1
    apply ContinuousMap.ext
    intro z
    simp only [ContinuousMap.comp_apply,ContinuousMap.mul_apply,ContinuousMap.coe_mk,
      probe,ContinuousMap.one_apply,Complex.ofReal_one,one_mul,halfEnvelope,envelope,g,carrier]
    rw [mul_comm]
  intro z
  simp only [fullHalf,position_base]
  rfl

include bg in
theorem order_base : OrderZero M 0 (fun _ : Window J => multiply (halfEnvelope M)) :=
  ⟨fun _ => ⟨pointwise area (halfEnvelope M),rfl⟩,fun _ => fullHalf M,
    fun _ => half_lives M,fun w => reads_half bg w,half_size M,fun _ => half_fixed M⟩

include bg in
theorem order_zero (l : ℕ) : OrderZero M l (fun _ : Window J => 0) := by
  have h := order_base (J := J) bg
  simpa only [sub_self] using (h.sub h).raise (Nat.zero_le l)

#print axioms half_size
#print axioms order_base
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
