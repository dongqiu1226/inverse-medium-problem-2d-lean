import HourADiagonal

/-!
Construct both maps that enter the mixed Gram operator. The output
mask has the small phase support, while the input mask is the
ordinary plateau. Its radius may exceed the final test support.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set Filter Topology MeasureTheory
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.SmoothRows (weighted)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.HourD (Operators BandGains)
open scoped Real

variable {a b h L A P : ℝ} {m n : Plane → ℝ} {χ l₀ : ℝ → ℝ}
    {u w : ResolvingRows} {l : Plane → ℝ} {κ : SpatialKernel}
    {W : LongChain.Op} {M : Signal →L[ℂ] BandData a b}

theorem weight_map (hm : Continuous m) (hn : Continuous n)
    {d : ℝ} (hd : 0 < d) (h₁ : ∀ x, d ≤ m x) (h₂ : ∀ x, d ≤ n x) :
    ∃ W : LongChain.Op, ‖W‖ ≤ d⁻¹ ∧ ActsBy W (fun x => ((Real.sqrt (m x*n x):ℝ):ℂ)⁻¹) := by
  have he (x : Plane) : d ≤ Real.sqrt (m x*n x) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul (h₁ x) (h₂ x) hd.le (hd.le.trans (h₁ x)))
  obtain ⟨W,hW,hw⟩ := spatial_map
    (show Measurable (fun x => (Real.sqrt (m x*n x))⁻¹) by fun_prop)
    (inv_nonneg.mpr hd.le) (fun x => by
      rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      simpa only [one_div] using one_div_le_one_div_of_le hd (he x))
  refine ⟨W,hW,?_⟩
  intro f
  filter_upwards [hw f] with x hx
  rwa [← Complex.ofReal_inv]

theorem positive_mask (hh : 0 < h) (hm : Continuous m)
    (hl : Continuous l) (hu : positiveRows u) (κ : SpatialKernel) :
    positiveRows (maskRow h κ (planeMask l) m u) := by
  intro x hx
  have hp := div_pos (Real.sqrt_pos.2 hx) hh
  have hc : Continuous (fun z : Plane × ℝ => (z.1,Real.sqrt z.2/h)) := by fun_prop
  simp_rw [plane_mask_row]
  exact ((hl.comp continuous_fst).mul (hm.sqrt.comp continuous_fst)).continuousAt.smul
    ((hu (x.1,Real.sqrt x.2/h) hp).comp (f := fun z : Plane × ℝ => (z.1,Real.sqrt z.2/h)) (x := x) hc.continuousAt)

theorem input_profile (hh : 0 < h) (hm : Continuous m) (hn : Continuous n)
    (hl : Continuous l) (hl' : HasCompactSupport l)
    (hu : positiveRows u) (hw : positiveRows w) (hχ : Profile χ) (κ : SpatialKernel) :
    Continuous (bandProfile χ (inputRows h κ l m n u w)) ∧
      ∃ B : ℝ, ∀ z, ‖bandProfile χ (inputRows h κ l m n u w) z‖ ≤ B := by
  let Y := inputRows h κ l m n u w
  have hz (E : ℝ) (hE : E ≤ 0) : ∀ᶠ t in 𝓝 E, χ t = 0 := by
    have ho : E ∉ tsupport χ := fun h => hE.not_gt (hχ.positive h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
      (show E ∈ (tsupport χ)ᶜ from ho)] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  have hc : Continuous (bandProfile χ Y) :=
    profile_on_positive hχ.smooth.continuous hz (positive_mask hh hm hl hu κ)
      (positive_mask hh hn hl hw κ)
  obtain ⟨B,hB⟩ := (hl'.isCompact.prod hχ.compact.isCompact).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨hc,max B 0,?_⟩
  rintro ⟨x,E⟩
  by_cases hx : x ∈ tsupport l
  · by_cases he : E ∈ tsupport χ
    · exact (hB (x,E) ⟨hx,he⟩).trans (le_max_left _ _)
    · simp [bandProfile,image_eq_zero_of_notMem_tsupport he]
  · have hz : angularPair 0 0 = 0 := norm_eq_zero.mp (by simp [angular_pair_norm])
    simp [bandProfile,inputRows,maskPair,plane_mask_row,image_eq_zero_of_notMem_tsupport hx,hz,
      norm_smul,angular_pair_norm]

theorem make_branch (hh : 0 < h) (hm : Continuous m) (hn : Continuous n)
    (hm' : ∀ x, 0 < m x) (hn' : ∀ x, 0 < n x)
    (hl : plateau l (3/2) 2) (hu : positiveRows u) (hv : positiveRows w)
    (hχ : Profile χ) (hw : ActsBy W (fun x => ((Real.sqrt (m x*n x):ℝ):ℂ)⁻¹))
    (κ : SpatialKernel) (M : Signal →L[ℂ] BandData a b) :
    ∃ Q : LongChain.Op, ∃ g : GramBranch Q W a b h,
      g.s = u ∧ g.t = w ∧ g.χ = χ ∧ g.M = M ∧ g.l = l ∧ g.m = m ∧ g.n = n ∧ g.κ = κ := by
  obtain ⟨hc,B,hB⟩ := input_profile hh hm hn hl.1.continuous (plateau_compact hl) hu hv hχ κ
  have hs : ∀ x ∉ tsupport l, ∀ E,
      (inputRows h κ l m n u w).1 E x = 0 ∨ (inputRows h κ l m n u w).2 E x = 0 := by
    intro x hx E
    left
    simp [inputRows,maskPair,plane_mask_row,image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨N,hN⟩ := create_measurement a b hc (plateau_compact hl).isCompact hs
  exact ⟨gramOperator h M N,⟨M,N,m,n,l,κ,χ,u,w,B,hm',hn',hw,
    fun x hx => hl.2.2.2.1 x (by linarith),hχ.smooth.continuous,hN,hc,hB,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {m₀ n₀ : ℝ → Plane → ℝ} {B J : Symbol} {ω : ℝ → ℝ}

theorem measured_branches (hd : DiagonalEstimate m₀ n₀ B J χ ω a b A)
    (hχ : Profile χ) (hl : plateau l (3/2) 2) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ R : FieldPair, Continuous (bandProfile χ R) →
      (∀ x ∉ footprint B, ∀ E, R.1 E x = 0) →
      windowLoss a b h 0 A χ ω R.1 R.1 (fieldKernel m₀ B B χ h) →
      windowLoss a b h 0 A χ ω R.2 R.2 (fieldKernel n₀ J J χ h) →
      Continuous (m₀ h) → Continuous (n₀ h) → (∀ x, 0 < m₀ h x) → (∀ x, 0 < n₀ h x) →
      ∀ u w : ResolvingRows, positiveRows u → positiveRows w →
      ∀ W : LongChain.Op, ActsBy W (fun x => ((Real.sqrt (m₀ h x*n₀ h x):ℝ):ℂ)⁻¹) →
      ∀ κ : SpatialKernel, ∃ Q : LongChain.Op, ∃ g : GramBranch Q W a b h,
        g.s = u ∧ g.t = w ∧ g.χ = χ ∧ g.l = l ∧ g.m = m₀ h ∧ g.n = n₀ h ∧ g.κ = κ ∧
        measuresRows χ R g.M ∧ ‖g.M‖ ≤ 4*π*h*P ∧
        kernelAction Q (productKernel a b h χ R (inputRows h κ l (m₀ h) (n₀ h) u w)) := by
  obtain ⟨P,hP,H⟩ := hd
  refine ⟨P,hP,?_⟩
  filter_upwards [H,self_mem_nhdsWithin] with h h₀ hh
  intro R hc hs h₁ h₂ hm hn hm' hn' u w hu hv W hw κ
  have hh' : 0 < h := hh
  obtain ⟨M,hM,_,hP⟩ := h₀ R hc hs h₁ h₂
  obtain ⟨Q,g,he,hf,hχ',hg,hl',hm₁,hn₁,hκ⟩ :=
    make_branch hh' hm hn hm' hn' hl hu hv hχ hw κ M
  refine ⟨Q,g,he,hf,hχ',hl',hm₁,hn₁,hκ,hg.symm ▸ hM,hg.symm ▸ hP,?_⟩
  have hN := g.hN
  rw [he,hf,hχ',hl',hm₁,hn₁,hκ] at hN
  rw [g.gram,hg]
  exact gram_acts hh' hM hN

end Helmholtz.Nontrapping.ShellGain.Causal
end
