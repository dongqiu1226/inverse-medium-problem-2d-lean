import ChartReduction21

/-! The fixed spectral cutoff estimate follows from the compact
spectral action and the same off-core composition error used to
construct the chart rules. No new functional calculus input. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000

theorem residual_difference (hq : SemiclassicalResidual S k Q)
    (hb : SemiclassicalResidual S k B) : SemiclassicalResidual S k (Q - B) := by
  intro l r
  obtain ⟨C,hC⟩ := hq l r
  obtain ⟨D,hD⟩ := hb l r
  refine ⟨C+D,?_⟩
  intro n
  obtain ⟨T,ht,he⟩ := hC n
  obtain ⟨V,hv,hf⟩ := hD n
  refine ⟨T-V,?_,?_⟩
  · rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add ht hv)
  intro i j x hx y hy
  simp only [Pi.sub_apply,sub_apply,inner_sub_left,he i j x hx y hy,hf i j x hx y hy,mul_sub]

theorem central_cut (hA : ZeroEstimate A) (hp : ∀ n, 0 < scale k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) (hq : (calculus A p S k).admissible Q) :
    ∃ B, (calculus A p S k).admissible B ∧
      (calculus A p S k).support Q ⊆ (calculus A p S k).core B := by
  obtain ⟨q,hs,hc,ht,he⟩ := plateau (live_compact hq) (phase_open p) (confined A p S k Q hq)
  obtain ⟨B,hb,_,hh⟩ := exact_symbol A p S k hA hp hz hs hc ht
  exact ⟨B,hb,fun x hx => hh x (he x hx)⟩

theorem residual_cut (hA : ZeroEstimate A) (hp : ∀ n, 0 < scale k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) (d : Resolution S)
    (action : CompactAction A p S k)
    (off : OrdinaryComposition A p S k) :
    CutoffError A p S k := by
  intro χ hs hc hd L hL Q hq hide
  let g := fun z : ℝ × ℝ × ℝ => χ z.2.2
  have hg (u : ℝ) (_ : u ∈ Icc (0:ℝ) 1) (v : ℝ) (_ : v ∈ Icc (0:ℝ) 1) (z : ℝ) :
      ContDiffAt ℝ ∞ g (u,v,z) := by
    have H : ContDiff ℝ ∞ g := hs.comp (contDiff_snd.comp contDiff_snd)
    exact H.contDiffAt
  have support (u v z : ℝ) (h : z ∉ tsupport χ) : g (u,v,z) = 0 := by
    change χ z = 0
    exact image_eq_zero_of_notMem_tsupport h
  have h0 (_ : ℕ) : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨B,hb,hcover⟩ := central_cut hA hp hz hq
  obtain ⟨hbl,_,hcore⟩ := action _ hg _ hc.isCompact hd support (compact_jets hg hc.isCompact)
    (fun _ => 0) (fun _ => 0) h0 h0 L hL B hb
  have core (x) (hx : x ∈ (calculus A p S k).support Q) :
      x ∈ (calculus A p S k).core (fun n => (B n).comp (L n)) :=
    hcore x (hcover hx) ⟨{y | χ (chartEnergy f y) = 1},hide x hx,
      Eventually.of_forall (fun _ _ hy => hy)⟩
  have err (V) (hv : (calculus A p S k).admissible V)
      (hs : (calculus A p S k).support Q ⊆ (calculus A p S k).core V) :
      SemiclassicalResidual S k (restricted Q V) := by
    refine off Q V hq hv (live_compact hq) (finite_core hq ?_)
    intro x _
    by_cases h : x ∈ Germ A p S k Q 0
    · exact Or.inl h
    exact Or.inr (hs h)
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn hs.continuous.continuousOn
  let c := fun n j : ℕ => (χ (((j:ℝ)+1/2)/k n):ℂ)
  have hcoef (n j) : ‖c n j‖ ≤ |C| := by
    unfold c
    rw [Complex.norm_real]
    by_cases h : ((j:ℝ)+1/2)/k n ∈ tsupport χ
    · exact (hC _ h).trans (le_abs_self _)
    rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    exact abs_nonneg _
  have h := residual_difference (residual_right d hcoef hL (err B hb hcover))
    (err _ hbl (fun x hx => core x hx))
  convert h using 1
  funext n
  apply ContinuousLinearMap.ext
  intro x
  simp only [restricted,Pi.sub_apply,sub_apply,comp_apply,id_apply,map_sub]
  abel

#print axioms residual_cut
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
