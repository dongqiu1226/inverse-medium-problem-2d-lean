import DeliveryA
import Helmholtz.BranchAssembly

/- Sections 2–3. The only kernel integrability assumption below is on G,
before either medium or angle is selected. Both Born sources are handled
on the physical disk. The wave models and angular input are still required. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Real
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic
open Helmholtz.ScatteringPhysical Helmholtz.Continuation.GrafDensity
open Helmholtz.Main

namespace Helmholtz.ScatteringPhysical
local notation "Pt" => Helmholtz.Data.Plane

theorem disk_bound_continuous {f : Pt → ℂ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ᵐ x ∂diskMeasure, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Pt) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

theorem kernel_finite_of_raw_integral {k : ℝ} {a b : Medium} {v w : ℝ → Pt → ℂ}
    {G : Pt → Pt → ℂ}
    (hG : Integrable (Function.uncurry G) (diskMeasure.prod diskMeasure))
    (hv : ∀ θ, solution a k θ (v θ)) (hw : ∀ θ, solution b k θ (w θ)) :
    KernelFinite k a b v w G := by
  have cs {m : Medium} {u : ℝ → Pt → ℂ} (hu : ∀ θ, solution m k θ (u θ)) (d : ℝ) :
      Continuous (source k m u d) :=
    ((Complex.ofRealCLM.continuous.comp m.cont).sub continuous_const).mul
      (hu d).1.continuous
  have rows : ∀ᵐ x ∂diskMeasure, Integrable (G x) diskMeasure :=
    ((integrable_prod_iff hG.aestronglyMeasurable).mp hG).1
  have row {f : Pt → ℂ} (hf : Continuous f) :
      ∀ᵐ x ∂diskMeasure, Integrable (fun y => G x y * f y) diskMeasure := by
    obtain ⟨_,hb⟩ := disk_bound_continuous hf
    exact rows.mono fun x hx => hx.mul_bdd hf.aestronglyMeasurable hb
  refine ⟨fun d => row (cs hv d),fun d => row (cs hw d),?_⟩
  intro t d
  have hf := cs hv (t+π)
  have hg : Continuous (changedSource k a b v w d) := (cs hv d).sub (cs hw d)
  obtain ⟨M,hm⟩ := disk_bound_continuous hf
  obtain ⟨N,hn⟩ := disk_bound_continuous hg
  have h₁ : ∀ᵐ p ∂(diskMeasure.prod diskMeasure), ‖source k a v (t+π) p.1‖ ≤ M :=
    Measure.quasiMeasurePreserving_fst.ae hm
  have h₂ : ∀ᵐ p ∂(diskMeasure.prod diskMeasure), ‖changedSource k a b v w d p.2‖ ≤ N :=
    Measure.quasiMeasurePreserving_snd.ae hn
  have hj := hG.mul_bdd (hg.comp continuous_snd).aestronglyMeasurable h₂
  apply (hj.mul_bdd (hf.comp continuous_fst).aestronglyMeasurable h₁).congr
  exact Eventually.of_forall fun p => mul_comm _ _
end Helmholtz.ScatteringPhysical

namespace Helmholtz.Continuation.Original.Sobolev
local instance branchAngle : Fact (0 < 2 * π) := ⟨by positivity⟩
local notation "Pt" => Helmholtz.Data.Plane
variable {D Y X Z Q R E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  [NormedAddCommGroup E] [CompleteSpace E]

/-- Use a single Green kernel for the full medium family. Wave solutions
are constructed separately for the two harmonic data. -/
theorem branches_from_wave_models {S : Set Medium} {F : Forward} {k₀ : ℝ}
    (hk : 0 < k₀)
    (fc : ∀ a ∈ S, ContinuousOn (F a) (Ioi 0))
    (G : ℝ → Pt → Pt → ℂ)
    (sym : ∀ k : ℝ, 0 < k → ∀ x y, G k x y = G k y x)
    (hg : ∀ k : ℝ, 0 < k → Integrable (Function.uncurry (G k))
      (Helmholtz.ScatteringPhysical.diskMeasure.prod Helmholtz.ScatteringPhysical.diskMeasure))
    (data : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∃ A T A₀ P C L : ℝ, 0 ≤ A ∧ 0 ≤ T ∧ 0 ≤ A₀ ∧ 0 ≤ P ∧ 0 ≤ C ∧ 0 ≤ L ∧
      ∀ a ∈ S, ∀ datum : ℂ → ℂ → ℂ, datum = H₁ ∨ datum = H₂ →
      ∀ K : ℝ, k₀ ≤ K →
        ∃ (m : WaveModel D Y X Z Coeff Q R realise datum A T) (M : ℝ → Angle → Coeff),
          Prepared E m (fun k => standard (M k)) ρ K A₀ P C L ∧
          ∀ k ∈ Icc (ρ*K) K, MemLp (M k) 2 σ ∧
            ∃ v : ℝ → Pt → ℂ, VolumeSolution k a v (G k) ∧ represents k v (F a k) ∧
              ∀ t, SameDisk (realise (onAngles (M k) t)) (fun x => field k v t (chart.symm x))) :
    PhysicalBranches S F k₀ := by
  intro ρ hρ hr
  obtain ⟨A,T,A₀,P,C,L,ha,ht,ha₀,hp,hc,hl,H⟩ := data ρ hρ hr
  refine ⟨A,grafConstant ρ A₀ P C L,T,grafDecay,ha,
    (grafConstant_bounds (α:=ρ) (C:=C) (L:=L) ha₀ hp).1.le,ht,grafDecay_pos,?_⟩
  intro a ha' b hb' K hK
  have hk' := hk.trans_le hK
  have inside : Icc (ρ*K) K ⊆ Ioi (0:ℝ) :=
    fun _ hz => (mul_pos hρ hk').trans_le hz.1
  have hi : ContinuousOn (mismatch F a b) (Icc (ρ*K) K) :=
    ((fc a ha').sub (fc b hb')).norm.mono inside
  obtain ⟨m,M,pm,hm⟩ := H a ha' H₁ (Or.inl rfl) K hK
  obtain ⟨n,N,pn,hn⟩ := H b hb' H₂ (Or.inr rfl) K hK
  obtain ⟨U,hu,zu⟩ := build_branch hρ hk' ha₀ hp hc hl m (Or.inl rfl) pm
  obtain ⟨V,hv,zv⟩ := build_branch hρ hk' ha₀ hp hc hl n (Or.inr rfl) pn
  refine ⟨hi.integrableOn_compact isCompact_Icc,M,N,U,V,hu,hv,zu,zv,
    fun k h => ⟨(hm k h).1,(hn k h).1⟩,?_⟩
  intro k h
  obtain ⟨v,sv,rv,ev⟩ := (hm k h).2
  obtain ⟨w,sw,rw',ew⟩ := (hn k h).2
  exact ⟨v,w,G k,sym k (inside h),sv,sw,
    kernel_finite_of_raw_integral (hg k (inside h)) sv.solves sw.solves,
    rv,rw',ev,ew⟩
end Helmholtz.Continuation.Original.Sobolev
end
