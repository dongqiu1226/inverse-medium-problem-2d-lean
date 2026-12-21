import NextA2Uniform

/-! Left inverse and principal summation at the level of actual L²
operators. The choice of the inverse precedes the spectral measurements,
the long branches, the index set, and any increase in the final bound. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory LongChain EscapeGraph
open Helmholtz.P1S4Joint (Parameters)
open Helmholtz.ShortSymbol (Symbol principal)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (plateau)
open scoped ContDiff

variable {l u L s c δ C₀ C h : ℝ} {m n : Plane → ℝ} {N : ℕ}
  {B : Fin N → Symbol} {χ : ℝ → ℝ} {θ : Plane → ℝ} {φ : Plane → ℂ}
  {T P : ℝ → Op}

def gramWeight (m n : Plane → ℝ) (x : Plane) := ((Real.sqrt (m x*n x):ℝ):ℂ)⁻¹

theorem gram_weight_eq (m n : Plane → ℝ) : gramWeight m n = castReal (inputWeight m n) := by
  funext x
  rw [gramWeight,castReal,inputWeight,Complex.ofReal_inv]

structure Prepared (T P : ℝ → Op) (B : Fin N → Symbol) (χ : ℝ → ℝ)
    (l u L δ C₀ : ℝ) where
  V : (Plane → ℝ) → (Plane → ℝ) → ℝ → Op
  rapid : ∀ {I : Type} {m n : I → ℝ → Plane → ℝ} {h₀ : ℝ}, 0 < h₀ →
    (∀ i h, 0 < h → h < h₀ → EligiblePair (m i h) (n i h) l u L δ) →
    RapidInverse (fun i h => V (m i h) (n i h) h)
  patch : ∀ {m n : Plane → ℝ} {h C : ℝ} {W : Op} {full Q A : Fin N → Op},
    0 < h → h ≤ 1 → C₀ ≤ C → EligiblePair m n l u L δ →
    ActsBy W (gramWeight m n) → integralRep (∑ j, Q j) (outputKernel B χ m n h) →
    (∀ j, ‖(full j-A j)-Q j‖ ≤ C*h^(3/4:ℝ)) →
    (∀ j, ‖A j‖ ≤ C) → (∀ j, ‖A j - (A j).comp (P h)‖ ≤ C*h) →
    ∃ sl : PatchSlice (T h) (P h) (V m n h) W A h C, sl.full = full ∧ sl.principal = Q

variable {F : Parameters × Plane → ℂ} {b R : ℝ}
  {V : (Plane → ℝ) → (Plane → ℝ) → ℝ → Op}

theorem assemble_patch (hl : 0 < l) (hu : l ≤ u) (hw : Windows B B χ)
    (hθ : plateau θ (4/3) (3/2)) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hT : SymbolOf T target) (hP : SymbolOf P φ) (hc : 0 < c)
    (H : BoundsAt F B χ φ l u L δ b) (hb : 0 < b) (ht : Tails R)
    (hh : 0 < h) (hs : h ≤ 1) (hC : max b (b*R) ≤ C)
    (hm : EligiblePair m n l u L δ)
    (hp : PositiveOnShell (massSymbol m n B B χ) (inputWeight m n) (castReal θ) target c)
    (hf : Template.fiber F ∘ sampleAt m n = inverseSymbol m n B B χ (castReal θ) target)
    {D W : Op} {full Q A : Fin N → Op} (hd : integralRep D (leftKernel F m n h))
    (hW : ActsBy W (gramWeight m n)) (hq : integralRep (∑ j, Q j) (outputKernel B χ m n h))
    (hshort : ∀ j, ‖(full j-A j)-Q j‖ ≤ C*h^(3/4:ℝ))
    (hbound : ∀ j, ‖A j‖ ≤ C) (hloc : ∀ j, ‖A j - (A j).comp (P h)‖ ≤ C*h) :
    ∃ sl : PatchSlice (T h) (P h) D W A h C, sl.full = full ∧ sl.principal = Q := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hC
  let E := commonEnvelope hh hs hb.le ht h₂
  let Z : Profiles E := profiles H hm hh hs hb.le ht h₂ h₁
  obtain ⟨U,hU⟩ := cast_operator hθ
  obtain ⟨ρ,hr⟩ := range_cut hl hu
  have hm' := mass_slice hr hw hm.1.toValues
  have hinv : Z.SymbolInverse (physical target h) (castReal θ) := by
    apply actual_inverse Z hh hc hp target_smooth target_compact
      (fun x => (hm' x).1) (fun x => (hm' x).2)
    · intro x
      exact congrArg (fun f : Plane → ℂ => physical f h) (congrFun hf x)
    · exact fun _ => rfl
    exact fun _ => rfl
  rw [gram_weight_eq] at hW
  rw [outputKernel_eq hl hu hw hm.1.toValues hh] at hq
  have hpcont : Continuous (Function.uncurry (fun x y => physical φ h (x-y))) :=
    (kernel_cont hφ hk hh).comp (continuous_fst.sub continuous_snd)
  exact ⟨⟨E,Z,physical target h,castReal θ,fun x y => physical φ h (x-y),U,full,Q,
    hd,hW,kernel_rep hT target_smooth target_compact hh,hU,kernel_rep hP hφ hk hh,
    hq,hinv,kernel_cont target_smooth target_compact hh,H.out hh,hpcont,
    fun x y => H.pad hh (x-y),(cast_smooth hθ).continuous,cast_complement hθ,cast_one hθ,
    hshort,hbound,hloc⟩,rfl,rfl⟩

theorem prepare (hB : Incoming B s) (hχ : BandLight χ l u)
    (hl : 0 < l) (hu : l ≤ u) (hL : 1 ≤ L)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hT : SymbolOf T target) (hP : SymbolOf P φ) :
    ∃ δ C₀ : ℝ, 0 < δ ∧ 0 < C₀ ∧ Nonempty (Prepared T P B χ l u L δ C₀) := by
  obtain ⟨θ,hθ⟩ := spatial_pad
  obtain ⟨δ,c,hδ,hc,he⟩ := hB.ellipticity hθ hl hu hχ
  obtain ⟨ρ,hr⟩ := range_cut hl hu
  obtain ⟨r,hs,hs'⟩ := safe_reciprocal hc
  have hw := hB.windows hχ.profile
  let F := inverseModel ρ B B χ (castReal θ) target r
  have hf : Template F := inverse_template hr hw (cast_smooth hθ)
    (cast_compact hθ) target_smooth target_compact hs
  obtain ⟨b,hb,H⟩ := common_bounds hf hl hu hL hw hφ hk δ
  obtain ⟨R,hR,hR'⟩ := plane_tail
  obtain ⟨V,hV⟩ := choose_inverse H hb hR hR'
  refine ⟨δ,max b (b*R),hδ,hb.trans_le (le_max_left _ _),⟨⟨V,?_,?_⟩⟩⟩
  · intro I m n h₀ hh₀ hm
    apply hf.sampled_rapid (δ:=min h₀ 1) (by positivity)
    intro i h hh hh'
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hh'
    have hi := hm i h hh ha
    exact ⟨sampleAt (m i h) (n i h),(hi.1.sample hL).cont,hV hi hh hb.le⟩
  intro m n h C W full Q A hh hs hC hm hW hq hshort hbound hloc
  have hp := he hm.1.toValues hm.2
  exact assemble_patch hl hu hw hθ hφ hk hT hP hc H hb hR' hh hs hC hm hp
    (inverse_at hr hm.1.toValues hs' hp) (hV hm hh hs) hW hq hshort hbound hloc

end Helmholtz.Nontrapping.ShellGain.Arc
end
