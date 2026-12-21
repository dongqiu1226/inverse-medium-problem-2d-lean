import FinishCrossStaticComplexSymbol

/-! main.tex 952–1028, class C.
Complex left quantization with the multiplier on the right and
the h-dependent Fourier frequency in the same convention as 4.4. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension
open MeasureTheory Set Filter FourierTransform
open scoped ContDiff Topology Real
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Op)
open Helmholtz.ShortSymbol (Symbol UniformDerivatives)
open Helmholtz.P1S4Mode (mode mode_eq)
open Helmholtz.P1S4Quantize (Quantized)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (kernelAction)
open Helmholtz.Nontrapping.ShellGain.Measured
open Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
set_option maxHeartbeats 1200000

variable {h : ℝ} {L : Plane → ℂ} {A D : CSymbol} {a : Symbol} {Q P : Op}
    {z : ℂ} {u v : ℝ → Op} {w : ℝ → ℝ} {K H : ℝ → Plane → Plane → ℂ}

def Reads (a : CSymbol) (h : ℝ) (L : Plane → ℂ) (Q : Op) :=
  ∀ f : State, ∃ g : State,
    (∀ᵐ y : Plane ∂volume, g y = L y * f y) ∧
    ∀ᵐ x : Plane ∂volume,
      let k := fun ξ : Plane => mode x ξ * a x ((2*π*h) • ξ) * (𝓕 g : State) ξ
      Integrable k ∧ Q f x = ∫ ξ, k ξ

theorem real_reads {S : Set (Plane × Plane)} (hh : 0 < h) (hs : IsCompact S)
    (hc : ∀ x ξ, (x,ξ) ∉ S → a x ξ = 0) (ha : ∀ x, Continuous (a x))
    (hq : Quantized a h L Q) : Reads (lift a) h L Q := by
  intro f
  obtain ⟨g,hg,hx⟩ := hq f
  refine ⟨g,hg,?_⟩
  filter_upwards [hx] with x hx
  refine ⟨?_,hx⟩
  let b := fun ξ : Plane => mode x ξ * (a x ((2*π*h) • ξ):ℂ)
  have hd : Continuous b := by
    simp only [b,mode_eq]
    have hp := ha x
    fun_prop
  have hk : HasCompactSupport b := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hs.image (show Continuous (fun s : Plane × Plane => (2*π*h)⁻¹ • s.2) by fun_prop))
    intro ξ hξ
    refine ⟨(x,(2*π*h) • ξ),?_,inv_smul_smul₀ (by positivity) ξ⟩
    by_contra hn
    exact hξ (by simp [b,hc _ _ hn])
  exact (show MemLp b 2 volume from hd.memLp_of_hasCompactSupport hk).integrable_mul
    (Lp.memLp (𝓕 g : State))

theorem Reads.splice_rule (hp : Reads A h L P) (hq : Reads D h L Q) (z : ℂ) :
    Reads (splice z A D) h L (splice z P Q) := by
  intro f
  obtain ⟨g,hg,hx⟩ := hp f
  obtain ⟨g',hg',hy⟩ := hq f
  have he : g = g' := by
    apply Lp.ext
    filter_upwards [hg,hg'] with y hy hy'
    exact hy.trans hy'.symm
  subst g'
  refine ⟨g,hg,?_⟩
  filter_upwards [hx,hy,Lp.coeFn_sub (P f) (z • Q f),Lp.coeFn_smul z (Q f)]
    with x h₁ h₂ h₃ h₄
  let k := fun a : CSymbol => fun ξ : Plane =>
    mode x ξ * a x ((2*π*h) • ξ) * (𝓕 g : State) ξ
  change Integrable (k A) ∧ P f x = ∫ ξ, k A ξ at h₁
  change Integrable (k D) ∧ Q f x = ∫ ξ, k D ξ at h₂
  change Integrable (k (splice z A D)) ∧ (P f - z • Q f : State) x =
    ∫ ξ, k (splice z A D) ξ
  have hk : k (splice z A D) = fun ξ => k A ξ - z * k D ξ := by
    funext ξ
    simp only [k,splice,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hk,h₃,Pi.sub_apply,h₄,Pi.smul_apply,smul_eq_mul,h₁.2,h₂.2,
    integral_sub h₁.1 (h₂.1.const_mul z),integral_const_mul]
  exact ⟨h₁.1.sub (h₂.1.const_mul z),rfl⟩

theorem read_outputs {a : Bool → Bool → CSymbol} {Q : Bool → Bool → Op}
    (p : ∀ i j, Reads (a i j) h L (Q i j)) : Reads (outputs a) h L (outputs Q) :=
  ((p false false).splice_rule (p false true) (-Complex.I)).splice_rule
    ((p true false).splice_rule (p true true) (-Complex.I)) (-Complex.I)

def Bound (w : ℝ → ℝ) (u : ℝ → Op) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ‖u h‖ ≤ C*w h

theorem Bound.splice_rule (p : Bound w u) (q : Bound w v) (hz : ‖z‖ = 1) :
    Bound w (fun h => splice z (u h) (v h)) := by
  obtain ⟨C,hC,h₁⟩ := p
  obtain ⟨D,hD,h₂⟩ := q
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h₁,h₂] with h hp hq
  apply (norm_sub_le _ _).trans
  rw [norm_smul,hz,one_mul,add_mul]
  exact add_le_add hp hq

theorem bound_outputs {U : ℝ → Bool → Bool → Op}
    (p : ∀ i j, Bound w (fun h => U h i j)) :
    Bound w (fun h => outputs (U h)) :=
  ((p false false).splice_rule (p false true) (z := -Complex.I) (by simp)).splice_rule
    ((p true false).splice_rule (p true true) (z := -Complex.I) (by simp))
    (z := -Complex.I) (by simp)

theorem error_outputs {U A : ℝ → Bool → Bool → Op}
    (p : ∀ i j, Bound w (fun h => U h i j - A h i j)) :
    Bound w (fun h => outputs (U h) - outputs (A h)) := by
  have he : (fun h => outputs (U h) - outputs (A h)) =
      fun h => outputs (fun i j => U h i j - A h i j) := by
    funext h
    simp only [outputs,splice,smul_sub]
    abel
  rw [he]
  exact bound_outputs (U:=fun h i j => U h i j - A h i j) p

def Acts (u : ℝ → Op) (K : ℝ → Plane → Plane → ℂ) :=
  Bound (fun _ => 1) u ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), kernelAction (u h) (K h)

theorem Acts.splice_rule (p : Acts u K) (q : Acts v H) (hz : ‖z‖ = 1) :
    Acts (fun h => splice z (u h) (v h)) (fun h => splice z (K h) (H h)) :=
  ⟨p.1.splice_rule q.1 hz,(p.2.and q.2).mono fun _ he => splice_act he.1 he.2⟩

theorem act_outputs {U : ℝ → Bool → Bool → Op}
    {V : ℝ → Bool → Bool → Plane → Plane → ℂ}
    (p : ∀ i j, Acts (fun h => U h i j) (fun h => V h i j)) :
    Acts (fun h => outputs (U h)) (fun h => outputs (V h)) :=
  ((p false false).splice_rule (p false true) (z := -Complex.I) (by simp)).splice_rule
    ((p true false).splice_rule (p true true) (z := -Complex.I) (by simp))
    (z := -Complex.I) (by simp)

theorem act_full {U : ℝ → Bool → Bool → Bool → Bool → Op}
    {V : ℝ → Bool → Bool → Bool → Bool → Plane → Plane → ℂ}
    (p : ∀ i j k l, Acts (fun h => U h i j k l) (fun h => V h i j k l)) :
    Acts (fun h => combine (U h)) (fun h => combine (V h)) := by
  have d := fun i j k => (p i j k false).splice_rule (p i j k true)
    (z:=Complex.I) (by simp)
  have e := fun i j => (d i j false).splice_rule (d i j true) (z:=Complex.I) (by simp)
  have f := fun i => (e i false).splice_rule (e i true) (z := -Complex.I) (by simp)
  exact (f false).splice_rule (f true) (z := -Complex.I) (by simp)

#print axioms real_reads
#print axioms Reads.splice_rule
#print axioms read_outputs
#print axioms Bound.splice_rule
#print axioms bound_outputs
#print axioms error_outputs
#print axioms Acts.splice_rule
#print axioms act_outputs
#print axioms act_full
end Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension
end
