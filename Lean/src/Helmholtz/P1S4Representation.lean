import Helmholtz.P1S4Quantize

/-! Lemma 4.4, C. Kernel representation of the principal term,
with both right-hand spatial cutoffs included. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.ShortSymbol Helmholtz.P1S4Wave Helmholtz.P1S4Quantize
open Helmholtz.P1S4Regular Helmholtz.P1ShortJoin
namespace Helmholtz.P1S4Representation

def left (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) (L : Plane → ℂ) : Term :=
  fun h x y t => lead b χ (m h x) x (h⁻¹ • (x-y)) t * L y

def right (n : ℝ → Plane → ℝ) (d : Symbol) (χ : ℝ → ℝ) (L : Plane → ℂ) : Term :=
  fun h x y t => lead d χ (n h x) x (h⁻¹ • (x-y)) (-t) * L y

def frozen (m n : ℝ → Plane → ℝ) (b d : Symbol) (χ : ℝ → ℝ) (L : Plane → ℂ) : Term :=
  fun h x y t => left m b χ L h x y t * right n d χ L h x y t

variable {m n : ℝ → Plane → ℝ} {b d : Symbol} {χ : ℝ → ℝ} {L : Plane → ℂ}
    {l R c h : ℝ}

theorem exact_kernel (hw : Cutoffs b d χ l R c)
    (hm : ∀ x, 0 < m h x) (hn : ∀ x, 0 < n h x) (L : Plane → ℂ) :
    integrated (frozen m n b d χ L) h =
      kernel (principal (m h) (n h) b d χ) h (fun y => L y ^ 2) := by
  funext p
  let z := h⁻¹ • (p.1-p.2)
  have he (t) : frozen m n b d χ L h p.1 p.2 t =
      (lead b χ (m h p.1) p.1 z t * lead d χ (n h p.1) p.1 z (-t)) * L p.2 ^ 2 := by
    unfold frozen left right z
    ring
  unfold integrated kernel
  simp_rw [he,integral_mul_const,lead_integral hw p.1 z (hm p.1) (hn p.1),mul_assoc]
  rfl

theorem continuous_symbol (hw : Cutoffs b d χ l R c)
    {u v : Plane → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hp : ∀ x, 0 < u x) (hq : ∀ x, 0 < v x) :
    Continuous (Function.uncurry (principal u v b d χ)) := by
  obtain ⟨_,w⟩ := hw.window
  let G : Plane × Plane → P1S4Joint.Space :=
    fun p => (((u p.1,v p.1),p.1),p.2)
  have hg : Continuous G := by unfold G; fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  have hpos : G p ∈ P1S4Joint.positive := ⟨hp _,hq _⟩
  exact (P1S4Joint.smooth_values w hw.radius hw.bSmooth hw.dSmooth
    hw.χSmooth hpos).continuousAt.comp hg.continuousAt

theorem rows (hw : Cutoffs b d χ l R c)
    {u v : Plane → ℝ} (hc : Continuous (Function.uncurry (principal u v b d χ))) (x : Plane) :
    Integrable (fun ξ => (principal u v b d χ x ξ : ℂ)) := by
  obtain ⟨K,hK,hzero⟩ := hw.compact
  have h : Continuous (fun ξ => (principal u v b d χ x ξ : ℂ)) :=
    Complex.continuous_ofReal.comp (hc.comp
      (show Continuous (fun ξ : Plane => (x,ξ)) by fun_prop))
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd)
  intro ξ hξ
  refine ⟨(x,ξ),?_,rfl⟩
  by_contra he
  exact hξ (by simp [hzero u v x ξ he])

theorem frozen_rep (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ l R c)
    (hL : Measurable L) {Q : ℝ → Op}
    (hq : ∀ᶠ h in 𝓝[>] (0:ℝ), Quantized (principal (m h) (n h) b d χ) h
      (fun y => L y ^ 2) (Q h)) :
    represented (frozen m n b d χ L) Q := by
  obtain ⟨_,_,hu,_,h₁⟩ := hm.1
  obtain ⟨_,_,hv,_,h₂⟩ := hn.1
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,hq] with h hh h₃ h₄ hQ
  have hp (x) := hu.trans_le (h₃.2 x).1
  have hr (x) := hv.trans_le (h₄.2 x).1
  have hc := continuous_symbol hw h₃.1.continuous h₄.1.continuous hp hr
  rw [exact_kernel hw hp hr]
  exact ⟨kernel_measurable hc h (hL.pow_const 2),quantized_rep hh (rows hw hc) hQ⟩

#print axioms exact_kernel
#print axioms continuous_symbol
#print axioms rows
#print axioms frozen_rep
end Helmholtz.P1S4Representation
end
