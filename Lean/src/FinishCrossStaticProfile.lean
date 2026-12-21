import FinishCrossStatic
import FinishAPropagation
import NextD1Motion

/-! main.tex 800–806, class C. The spectral profile in 4.2 may be
complex. Its squared modulus records the exact energy support in the
real-valued separation predicate. The operator itself uses χ. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Topology
open Helmholtz.Interfaces Helmholtz.P1S4Profile Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.StaticConstruction.Standard
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Helmholtz.Nontrapping.ShellGain.Arc (motion_of_smooth)
namespace Helmholtz.Main.Evaluation.ComplexProfile
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {Q : Quantizer} {m : ℝ → Data.Plane → ℝ} {χ : ℝ → ℂ}
    {A D : Op} {U W : Pair → ℂ} {r s : ℝ → ℝ}
    {S : Set Pair} {T ε : ℝ} {b d : Kernel} {Φ : ℝ → ℝ → Pair → Pair}

def supportWeight (χ : ℝ → ℂ) (u : ℝ) := ‖χ u‖^2

theorem same_support (χ : ℝ → ℂ) : tsupport (supportWeight χ) = tsupport χ := by
  have he : Function.support (supportWeight χ) = Function.support χ := by
    ext x
    simp [Function.mem_support,supportWeight]
  exact congrArg closure he

def evolution (m : ℝ → Data.Plane → ℝ) (χ : ℝ → ℂ) (h t : ℝ) :=
  cfc (fun z : ℂ => Complex.exp (((-t*P1S4Calculus.energy z/h:ℝ):ℂ)*Complex.I) *
    χ (P1S4Calculus.energy z)) (Helmholtz.P1S4Resolvent.resolvent (m h) h)

theorem evolution_eq (hr : Profile (Complex.re ∘ χ)) (hi : Profile (Complex.im ∘ χ))
    (m : ℝ → Data.Plane → ℝ) (h t : ℝ) :
    evolution m χ h t = operator m (Complex.re ∘ χ) h t +
      Complex.I • operator m (Complex.im ∘ χ) h t := by
  let f := time (Complex.re ∘ χ) h t
  let g := time (Complex.im ∘ χ) h t
  have hc : Continuous f := continuous_time hr.smooth.continuous hr.compact hr.positive h t
  have hd : Continuous g := continuous_time hi.smooth.continuous hi.compact hi.positive h t
  let J := Helmholtz.P1S4Resolvent.resolvent (m h) h
  have he : evolution m χ h t = cfc (fun z => f z + Complex.I * g z) J := by
    apply cfc_congr
    intro z _
    simp only [f,g,time,Function.comp_apply]
    conv_lhs => rw [← Complex.re_add_im (χ (P1S4Calculus.energy z))]
    ring
  rw [he,cfc_add J f (fun z => Complex.I * g z) hc.continuousOn
    (continuous_const.mul hd).continuousOn,cfc_const_mul Complex.I g J hd.continuousOn]
  <;> rfl

theorem represent_join (hu : Represents A U) (hw : Represents D W) :
    Represents (A + Complex.I • D) (U + Complex.I • W) := by
  intro f hf
  filter_upwards [hu f hf,hw f hf,Lp.coeFn_add (A f) (Complex.I • D f),
    Lp.coeFn_smul Complex.I (D f)] with x h₁ h₂ h₃ h₄
  have he : (fun y => (U + Complex.I • W) (x,y) * f y) =
      fun y => U (x,y) * f y + Complex.I * (W (x,y) * f y) := by
    funext y
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
  rw [he]
  refine ⟨h₁.1.add (h₂.1.const_mul _),?_⟩
  change (A f + Complex.I • D f : State) x = _
  rw [h₃,Pi.add_apply,h₄,Pi.smul_apply,smul_eq_mul,h₁.2,h₂.2,
    integral_add h₁.1 (h₂.1.const_mul _),integral_const_mul]

theorem sandwich (B A C D : Op) :
    B.comp ((A + Complex.I • C).comp D) =
      B.comp (A.comp D) + Complex.I • B.comp (C.comp D) := by
  ext v : 1
  simp only [comp_apply,add_apply,smul_apply,map_add,map_smul]

def join (u v : ℝ → ℝ → Pair → ℂ) :=
  fun h t => u h t + Complex.I • v h t

theorem combine {u v w x : ℝ → ℝ → Pair → ℂ}
    (hr : tsupport r ⊆ tsupport (supportWeight χ))
    (hi : tsupport s ⊆ tsupport (supportWeight χ))
    (hu : PropagationBounds u w (separatedAt m Φ b d r ε) S T)
    (hv : PropagationBounds v x (separatedAt m Φ b d s ε) S T) :
    PropagationBounds (join u v) (join w x) (separatedAt m Φ b d (supportWeight χ) ε) S T := by
  have shrink {f : ℝ → ℝ} {h t : ℝ} (e : tsupport f ⊆ tsupport (supportWeight χ))
      (q : separatedAt m Φ b d (supportWeight χ) ε h t) : separatedAt m Φ b d f ε h t := by
    rintro z w hz hw ⟨E,hE,he⟩
    exact q z w hz hw ⟨E,e hE,he⟩
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hu.1,hv.1] with h a c t ht he z hz
    exact (a t ht (shrink hr he) z hz).add ((c t ht (shrink hi he) z hz).const_smul Complex.I)
  · obtain ⟨C,hC,h₁⟩ := hu.2.1
    obtain ⟨D,hD,h₂⟩ := hv.2.1
    refine ⟨C+D,add_pos hC hD,?_⟩
    filter_upwards [h₁,h₂] with h a c t ht z
    rw [join,Pi.add_apply,Pi.smul_apply,add_div]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Complex.norm_I,one_mul]
    exact add_le_add (a t ht z) (c t ht z)
  intro j N
  obtain ⟨C,hC,h₁⟩ := hu.2.2 j N
  obtain ⟨D,hD,h₂⟩ := hv.2.2 j N
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hu.1,hv.1,h₁,h₂] with h a c a' c' t ht he z hz
  have h₃ : ContDiffAt ℝ j (w h t) z := (a t ht (shrink hr he) z hz).of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  have h₄ : ContDiffAt ℝ j (x h t) z := (c t ht (shrink hi he) z hz).of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  erw [join,iteratedFDeriv_add_apply h₃ (h₄.const_smul Complex.I),
    iteratedFDeriv_const_smul_apply' h₄,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add (a' t ht (shrink hr he) z hz) (c' t ht (shrink hi he) z hz)

theorem lemma_4_2_complex (ordinary : Fixed.Euclidean.Rules Q) (peano : LinearPeano)
    (e : Interior) (hs : Smoothing m) (hu : LimitUniqueness m)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hp : tsupport χ ⊆ Ioi 0) :
    ∃ Ψ : ℝ → ℝ → Pair → Pair,
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z)) ∧
      ∀ (b d : Kernel) (B D : ℝ → Op), Cutoff b B → Cutoff d D →
      ∀ S : Set Pair, IsCompact S → ∀ T ε : ℝ, 0 < T → 0 < ε →
      ∃ U W, PropagationInput m Ψ (evolution m χ) U W b d B D (supportWeight χ) S T ε := by
  obtain ⟨_,l,g,q,t,v⟩ := ordinary.reduce
  have f := Fixed.rules l g q t v
  obtain ⟨M⟩ := motion_of_smooth peano hs hu
  have er := tsupport_comp_subset (g:=Complex.re) rfl χ
  have ei := tsupport_comp_subset (g:=Complex.im) rfl χ
  have hr : Profile (Complex.re ∘ χ) :=
    ⟨Complex.reCLM.contDiff.comp hc,hk.comp_left (g:=Complex.re) rfl,er.trans hp⟩
  have hi : Profile (Complex.im ∘ χ) :=
    ⟨Complex.imCLM.contDiff.comp hc,hk.comp_left (g:=Complex.im) rfl,ei.trans hp⟩
  refine ⟨M.flow,M.solves,?_⟩
  intro b d B D hb hd S hS T ε hT he
  obtain ⟨U,W,_,_,_,_,_,_,_,_,_,_,_,h₁,h₂⟩ :=
    lemma_4_2 f e hs hu M.flow M.solves hb hd hr hS hT he
  obtain ⟨V,X,_,_,_,_,_,_,_,_,_,_,_,h₃,h₄⟩ :=
    lemma_4_2 f e hs hu M.flow M.solves hb hd hi hS hT he
  have hcompact : HasCompactSupport (supportWeight χ) := by
    change IsCompact (tsupport (supportWeight χ))
    rw [same_support]
    exact hk.isCompact
  refine ⟨join U V,join W X,hs,hu,M.solves,hc.norm_sq ℝ,hcompact,
    (same_support χ).subset.trans hp,hb,hd,hS,hT,he,?_,
    combine (er.trans (same_support χ).symm.subset) (ei.trans (same_support χ).symm.subset) h₂ h₄⟩
  filter_upwards [h₁,h₃] with h a c s ht
  obtain ⟨a₁,a₂,a₃,a₄⟩ := a s ht
  obtain ⟨c₁,c₂,c₃,c₄⟩ := c s ht
  rw [evolution_eq hr hi,sandwich]
  exact ⟨a₁.add (c₁.const_smul Complex.I),a₂.add (c₂.const_smul Complex.I),
    represent_join a₃ c₃,represent_join a₄ c₄⟩

#print axioms same_support
#print axioms evolution_eq
#print axioms represent_join
#print axioms sandwich
#print axioms combine
#print axioms lemma_4_2_complex
end Helmholtz.Main.Evaluation.ComplexProfile
end
