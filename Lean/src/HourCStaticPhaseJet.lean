import HourCStaticTemporal
import Helmholtz.P1S4Composition

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


/-!
Positive derivative budgets on phase space after the unitary
dilation. The differentiated metric in physical coordinates involves
division by the dilation factor. This division is paid for at every
order by the single gain in UniformMetric.derivatives.
-/
section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

structure JetBound (f : Pair → F) (N : ℕ) (D : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  jets : ∀ z j, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j f z‖ ≤ D

theorem JetBound.pair {f : Pair → F} {g : Pair → G} {D : ℝ}
    (hf : JetBound f N D) (hg : JetBound g N D) : JetBound (fun z => (f z,g z)) N D := by
  refine ⟨hf.smooth.prodMk hg.smooth,?_⟩
  intro z j hj hu
  rw [iteratedFDeriv_prodMk (hf.smooth.contDiffAt (x:=z)) hg.smooth.contDiffAt
    (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)),ContinuousMultilinearMap.opNorm_prod]
  exact max_le (hf.jets z j hj hu) (hg.jets z j hj hu)

theorem constant_jet {D : ℝ} (hD : 1 ≤ D) (N : ℕ) (x : F) :
    JetBound (fun _ => x) N D := by
  refine ⟨contDiff_const,?_⟩
  intro z j hj hu
  rw [iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,norm_zero]
  exact zero_le_one.trans hD

theorem first_projection {f : Plane → F} (hf : ContDiff ℝ ∞ f) (j : ℕ) (z : Pair) :
    ‖iteratedFDeriv ℝ j (fun y : Pair => f y.1) z‖ ≤ ‖iteratedFDeriv ℝ j f z.1‖ := by
  let L := ContinuousLinearMap.fst ℝ Plane Plane
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    rw [one_mul]
    exact norm_fst_le v
  change ‖iteratedFDeriv ℝ j (f ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (contDiff_infty.mp hf j) z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)
end

def scalePhase (h : ℝ) := (unit h • ContinuousLinearMap.fst ℝ Plane Plane).prod
  (ContinuousLinearMap.snd ℝ Plane Plane)

theorem scalePhase_apply (h : ℝ) (z : Pair) : scalePhase h z = (unit h • z.1,z.2) := rfl

theorem phase_jets {C : ℝ} (hc : 1 ≤ C) (N : ℕ) (hh : 0 < h) (hu : unit h ≤ 1) :
    JetBound (scalePhase h) N C := by
  have he : ‖scalePhase h‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [scalePhase_apply,Prod.norm_def,norm_smul,Real.norm_of_nonneg (unit_pos hh).le,one_mul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (norm_fst_le z)) (norm_snd_le z)
  refine ⟨(scalePhase h).contDiff,?_⟩
  intro z j hj hu'
  refine (P1S4Rows.affine_budget (fun x => (scalePhase h).hasFDerivAt) he z j hj).trans ?_
  rwa [one_pow]

abbrev Differential := Plane →L[ℝ] ℝ

def scaledD (m : ℝ → Plane → ℝ) (h : ℝ) : Plane → Differential :=
  (unit h)⁻¹ • fderiv ℝ (P1S4Local.zoom (m h) 0 (unit h))

theorem scaledD_eq (hh : 0 < h) (ha : ContDiff ℝ ∞ (m h)) (x : Plane) :
    scaledD m h x = fderiv ℝ (m h) (unit h • x) := by
  rw [scaledD,Pi.smul_apply,P1S4Local.zoom_derivative (ha.differentiable (by simp)),
    inv_smul_smul₀ (unit_pos hh).ne',zero_add]

theorem scaledD_bound {C : ℝ} (hh : 0 < h) (ha : ContDiff ℝ ∞ (m h))
    (hj : ∀ j : ℕ, 1 ≤ j → j ≤ N+1 → ∀ x,
      ‖iteratedFDeriv ℝ j (P1S4Local.zoom (m h) 0 (unit h)) x‖ ≤ C*unit h) :
    ContDiff ℝ ∞ (scaledD m h) ∧ ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j (scaledD m h) x‖ ≤ C := by
  have hs : ContDiff ℝ ∞ (P1S4Local.zoom (m h) 0 (unit h)) :=
    ha.comp (show ContDiff ℝ ∞ (fun x : Plane => (0 : Plane) + unit h • x) by fun_prop)
  have hd : ContDiff ℝ ∞ (fderiv ℝ (P1S4Local.zoom (m h) 0 (unit h))) :=
    hs.fderiv_right (by simp)
  refine ⟨contDiff_const.smul hd,?_⟩
  intro j hu x
  rw [scaledD,iteratedFDeriv_const_smul_apply (contDiff_infty.mp hd j).contDiffAt,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (unit_pos hh).le),norm_iteratedFDeriv_fderiv]
  rw [inv_mul_le_iff₀ (unit_pos hh),mul_comm]
  exact hj _ (by omega) (by omega) _

def sampled (m : ℝ → Plane → ℝ) (h : ℝ) (z : Pair) : ℝ × Differential :=
  (m h (unit h • z.1),fderiv ℝ (m h) (unit h • z.1))

theorem metric_jets (hm : UniformMetric m) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), JetBound (sampled m h) N C ∧
      ∀ z, ‖(sampled m h z).2‖ ≤ C := by
  obtain ⟨C,hC,hj⟩ := hm.finite_jets (N+1)
  obtain ⟨_,_,_,_,ha⟩ := hm.bounds
  refine ⟨C,hC,?_⟩
  filter_upwards [hj,ha,self_mem_nhdsWithin,unit_small (C:=1)] with h hd hs hh hu
  have hh' : 0 < h := hh
  have hA : ContDiff ℝ ∞ (P1S4Local.zoom (m h) 0 (unit h)) :=
    hs.1.comp (show ContDiff ℝ ∞ (fun x : Plane => (0 : Plane) + unit h • x) by fun_prop)
  obtain ⟨hD,hD'⟩ := scaledD_bound (N:=N) hh' hs.1 hd
  have he : sampled m h = (fun z : Pair =>
      (P1S4Local.zoom (m h) 0 (unit h) z.1,scaledD m h z.1)) := by
    funext z
    rw [sampled,scaledD_eq hh' hs.1,P1S4Local.zoom,zero_add]
  rw [he]
  refine ⟨JetBound.pair ⟨hA.comp contDiff_fst,?_⟩ ⟨hD.comp contDiff_fst,?_⟩,?_⟩
  · intro z j hj hle
    rw [one_mul] at hu
    exact (first_projection hA j z).trans ((hd j hj (by omega) _).trans
      (mul_le_of_le_one_right (zero_le_one.trans hC) hu))
  · intro z j hj hle
    exact (first_projection hD j z).trans (hD' j hle _)
  intro z
  simpa only [norm_iteratedFDeriv_zero] using hD' 0 (Nat.zero_le _) z.1

#print axioms phase_jets
#print axioms scaledD_eq
#print axioms metric_jets
end Helmholtz.StaticConstruction
end
