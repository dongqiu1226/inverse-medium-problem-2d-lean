import FinishARows

/-! The tail bound is uniform over the prior. Compact-frequency
continuity is needed only for the individual pair. This resolves
the extra boundedness premise of the full-frequency estimates. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Data Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.ShellGain.Elliptic (RowCap)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (rowControl diskRow)
namespace Helmholtz.Main.Rows

variable {H : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {S : Set Medium} {F : Forward} {L k₀ a : ℝ}

theorem diagonal (h : RowCap S D 1 2) :
    ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ n ∈ S, rowControl (diskRow 2 (D.r n.n k)) C := by
  obtain ⟨C,δ,hC,hδ,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (1/δ)] with k hk hq n hn
  have ht : 1/k < δ := by
    rw [div_lt_iff₀ hk,mul_comm]
    exact (div_lt_iff₀ hδ).mp hq
  have he : 1/(1/k) = k := by field_simp
  exact h n hn _ (by positivity : 0 < 1/k) ht _ ⟨he.le,he.symm.le.trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩

theorem high (c : ClassicalFacts H) (ha : 0 < a) (p : PhysicalCuts D G L)
    (he : ∀ b ∈ G, Eligible a b) (hs : media S ⊆ G) (hf : ForwardProblem S F)
    (h : RowCap S D 1 2) (hk₀ : 0 < k₀) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ n ∈ S, ∀ m ∈ S, mismatch F n m k ≤ B := by
  obtain ⟨W,hW,hw⟩ := choose_data hf
  obtain ⟨C,hC,hh⟩ := measured_comparison c.nicholson c.relations c.exterior
    WFA2.circle_parseval hk₀
  obtain ⟨R,_,hr⟩ := diagonal h
  refine ⟨C*Real.sqrt (2*π*(R+R)^2),?_⟩
  filter_upwards [eventually_ge_atTop k₀,hr] with k hk hu n hn m hm
  have hp := hk₀.trans_le hk
  have h₁ : n.n ∈ media S := ⟨n,hn,rfl⟩
  have h₂ : m.n ∈ media S := ⟨m,hm,rfl⟩
  obtain ⟨u,hw₁⟩ := hW _ h₁ k hp
  obtain ⟨v,hw₂⟩ := hW _ h₂ k hp
  have e₁ := he _ (hs h₁)
  have e₂ := he _ (hs h₂)
  have or₁ := original (n:=n) e₁.1
  have or₂ := original (n:=m) e₂.1
  have obs₁ := physical_observations c.localSource hp or₁ hw₁
  have obs₂ := physical_observations c.localSource hp or₂ hw₂
  have h₃ := observed c ha p (hs h₁) e₁ hp or₁ obs₁
  have h₄ := observed c ha p (hs h₂) e₂ hp or₂ obs₂
  rw [hw.error hn hm hp]
  exact (hh k hk W _ _ _ _ or₁.2.2 or₂.2.2 obs₁ obs₂).trans
    (mul_le_mul_of_nonneg_left (near obs₁ obs₂ h₃ h₄ (hu n hn) (hu m hm)) hC.le)

theorem bounded (c : ClassicalFacts H) (ha : 0 < a) (p : PhysicalCuts D G L)
    (he : ∀ b ∈ G, Eligible a b) (hs : media S ⊆ G) (hf : ForwardProblem S F)
    (h : RowCap S D 1 2) (hk₀ : 0 < k₀) :
    ∀ n ∈ S, ∀ m ∈ S, BddAbove (mismatch F n m '' Ici k₀) := by
  obtain ⟨B,hB⟩ := high c ha p he hs hf h hk₀
  obtain ⟨T,hT⟩ := eventually_atTop.1 hB
  have hall (x : Medium) (hx : x ∈ S) : ContinuousOn (F x) (Icc k₀ T) :=
    (forward_continuous c hf hx (he _ (hs ⟨x,hx,rfl⟩)).1).mono
      (fun _ hy => hk₀.trans_le hy.1)
  intro n hn m hm
  have hc : ContinuousOn (mismatch F n m) (Icc k₀ T) :=
    ((hall n hn).sub (hall m hm)).norm
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max C B,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  rcases le_total k T with h'|h'
  · exact (hC (mem_image_of_mem _ (show k ∈ Icc k₀ T from ⟨hk,h'⟩))).trans (le_max_left _ _)
  exact (hT k h' n hn m hm).trans (le_max_right _ _)

#print axioms bounded
end Helmholtz.Main.Rows
end
