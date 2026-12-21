import ChartReduction21

/-! A common plateau for Q and the localized spectral multiplier.
The two product remainders have the same left factor. -/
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


theorem residual_sub (hq : SemiclassicalResidual S k Q)
    (hb : SemiclassicalResidual S k B) : SemiclassicalResidual S k (Q-B) := by
  intro l d
  obtain ⟨C,hC⟩ := hq l d
  obtain ⟨L,hL⟩ := hb l d
  refine ⟨C+L,?_⟩
  intro n
  obtain ⟨T,hT,eT⟩ := hC n
  obtain ⟨V,hV,eV⟩ := hL n
  refine ⟨T-V,?_,?_⟩
  · rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hT hV)
  intro i j x hx y hy
  rw [sub_apply,inner_sub_left,eT i j x hx y hy,eV i j x hx y hy,
    Pi.sub_apply,sub_apply,inner_sub_left,mul_sub]

theorem cutoff_from_composition (hA : ZeroEstimate A) (d : Resolution S)
    (hk : ∀ n, 1 ≤ k n) (hz : Tendsto (scale k) atTop (𝓝 0))
    (act : CompactAction A p S k) (prod : OrdinaryComposition A p S k) :
    CutoffError A p S k := by
  intro χ hs hc hd L hL Q hq hone
  let Ψ := calculus A p S k
  have hK := live_compact hq
  obtain ⟨q,hsm,hc',hd',he⟩ := plateau hK (phase_open p) (confined A p S k Q hq)
  obtain ⟨B,hb,_,hb1⟩ := exact_symbol A p S k hA
    (fun n => inv_pos.mpr (zero_lt_one.trans_le (hk n))) hz hsm hc' hd'
  have core : Ψ.support Q ⊆ Ψ.core B := fun x hx => hb1 x (he x hx)
  let g : ℝ × ℝ × ℝ → ℝ := fun x => χ x.2.2
  have hg : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, ∀ z : ℝ, ContDiffAt ℝ ∞ g (u,v,z) :=
    fun _ _ _ _ _ => (hs.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have zero (n : ℕ) : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨hbl,_,hbl1⟩ := act g hg _ hc hd (fun _ _ z hh => show χ z = 0 from image_eq_zero_of_notMem_tsupport hh)
    (compact_jets hg hc) (fun _ => 0) (fun _ => 0) zero zero L hL B hb
  let BL := fun n => (B n).comp (L n)
  have core' : Ψ.support Q ⊆ Ψ.core BL := by
    intro x hx
    exact hbl1 x (core hx) ⟨{y | χ (chartEnergy f y) = 1},hone x hx,
      Eventually.of_forall (fun _ _ hy => hy)⟩
  have er (P) (hp : Ψ.admissible P) (h : Ψ.support Q ⊆ Ψ.core P) :
      SemiclassicalResidual S k (restricted Q P) :=
    prod Q P hq hp hK (finite_core hq (fun _ _ => or_iff_not_imp_left.mpr (fun hn => h hn)))
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn hs.continuous.continuousOn
  have bd (x) : ‖χ x‖ ≤ |C| := by
    by_cases hh : x ∈ tsupport χ
    · exact (hC x hh).trans (le_abs_self _)
    rw [image_eq_zero_of_notMem_tsupport hh,norm_zero]
    exact abs_nonneg _
  let c := fun n j : ℕ => (χ (((j:ℝ)+1/2)/k n):ℂ)
  have hbound (n j) : ‖c n j‖ ≤ |C| := by
    simpa only [c,Complex.norm_real] using bd (((j:ℝ)+1/2)/k n)
  have rr := residual_sub (residual_right d hbound hL (er B hb core)) (er BL hbl core')
  have eq : (fun n => (restricted Q B n).comp (L n)) - restricted Q BL =
      (fun n => (Q n).comp (L n) - Q n) := by
    funext n
    apply ContinuousLinearMap.ext
    intro x
    simp only [Pi.sub_apply,restricted,BL,sub_apply,comp_apply,id_apply,map_sub]
    abel
  rwa [eq] at rr

#print axioms cutoff_from_composition
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
