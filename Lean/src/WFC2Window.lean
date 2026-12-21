import WFC2Powers
import WFC2Physical

/-! TeX 2489–2510 and 2586–2614, C. The fixed-order frequency window
from explicit 6.3 inputs and odd scattering variations (open 6.2).
The exponent L is selected before J. The pair is reused at every k. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (F : ℝ → DiskOp) {B : ℂ → ℂ}
    (lee : LeeFlow (Phase ℂ)) (e : OrthonormalBasis (Fin 2) ℝ ℂ)
    (A : Op ℂ (Act (Waves area))) (P D : CompOp ℂ (Act (Waves area)))

include lee in
set_option maxHeartbeats 3200000 in
theorem physical_window {X : Type*} {S : Set Medium} {T : Forward}
    (first second : X → Medium)
    (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (hw' : Position area coordinates A) (hd : WeylDefinitions A P D)
    (hB : Hankel.Outgoing B) (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (hlaw : ∀ k : ℝ, 1 ≤ k → FreeSourceLaw k (F k))
    (hT : Acoustic.ForwardProblem S T)
    {R n : ℕ} {r : ℝ} (hn : n+1 = 2*R) (hr' : 2 ≤ r) (hR : r^2 = (R:ℝ))
    (odd : OddVariationsGoal R (commonScatter M F) (includeHS (Y:=Waves arc) basis)) :
    ∃ L : ℕ, ∀ J : ℕ, 3 ≤ J → 4*r^2 < (J:ℝ) → 4*(L:ℝ) < J →
      ∀ (pair : ℕ → X) (Q : ℝ → ℝ) (q : ℝ), 0 < q →
      (∀ᶠ K : ℝ in atTop,
        let U := (⌈K⌉₊ : ℝ)
        let N := U ^ (1/(J:ℝ))
        let a := U^(-(1/r))/(2*Q N)
        let x := pair ⌈K⌉₊
        q ≤ Q N ∧ energyError (first x) (second x) = 2*a*Q N ∧
        first x ∈ S ∧ second x ∈ S ∧ OnProfile M N a (first x) ∧ OnProfile M N (-a) (second x)) →
      ∀ᶠ K : ℝ in atTop,
        let N := (⌈K⌉₊ : ℝ) ^ (1/(J:ℝ))
        FixedWindow (fun x => energyError (first x) (second x))
          (fun x => mismatch T (first x) (second x)) (pair ⌈K⌉₊) K N r ∧ N^2 ≤ K^(1/r^2 : ℝ) := by
  have hg := common_growth basis M F lee e A P D bg hb hl hr hz hw hw' hd hB hj hu hf 1
  let : StarModule ℝ (Act (Waves arc)) := disk_star
  obtain ⟨L,hwin⟩ := window_from_variations (ideal basis) odd hg hn hr' hR
    (fun x => energyError (first x) (second x)) (fun x => mismatch T (first x) (second x))
  obtain ⟨N₀,_,hjoint⟩ := joint_slab basis M F bg hb hj hu hf
  obtain ⟨N₁,hN₁,hprof⟩ := M.profile_margin bg hb
  refine ⟨L,?_⟩
  intro J hJ hJr hJL pair Q q hq hpair
  refine hwin J (Real.sqrt (2*π)) hJ hJr hJL (Real.sqrt_nonneg _) ?_ pair Q q hq ?_
  · obtain ⟨P₀,s,hP,hs,h⟩ := analytic_jets basis M F bg hb hj hu hf (2*R) J
    refine ⟨P₀,s,hP,hs,?_⟩
    filter_upwards [h] with N hN
    intro k hk
    exact ⟨(hN k hk).1,fun j _ => (hN k hk).2 j⟩
  · have hp : 0 < (J:ℝ) := by exact_mod_cast (by omega : 0 < J)
    have ht : Tendsto (fun K : ℝ => (⌈K⌉₊ : ℝ) ^ (1/(J:ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0:ℝ) < 1/(J:ℝ))).comp
        (tendsto_atTop_mono (fun K : ℝ => Nat.le_ceil K) tendsto_id)
    filter_upwards [hpair,ht.eventually (eventually_ge_atTop N₀),
      ht.eventually (eventually_ge_atTop N₁)] with K hK hn₀ hn₁
    let U := (⌈K⌉₊ : ℝ)
    let N := U ^ (1/(J:ℝ))
    let a := U^(-(1/r))/(2*Q N)
    obtain ⟨hQ,hgap,h₁,h₂,hm,hp'⟩ := hK
    refine ⟨hQ,hgap,?_⟩
    intro ha ha' k hk
    have hkl := (one_le_pow₀ (hN₁.trans hn₁)).trans hk.1
    have hav : |a| ≤ (3/2)*(N^3)⁻¹ := by
      rw [abs_of_pos ha]
      linarith
    have h₃ := forward_readout M N k (F k) a hkl (hf k hkl).2
      (hprof N hn₁ a hav) (hlaw k hkl) hm hT h₁
    have h₄ := forward_readout M N k (F k) (-a) hkl (hf k hkl).2
      (hprof N hn₁ (-a) (by rw [abs_neg];exact hav)) (hlaw k hkl) hp' hT h₂
    exact (hjoint N hn₀ k hkl).2 T _ _ a ha ha' h₃ h₄ n

#print axioms physical_window
end Cone
end Helmholtz.Instability.P1HS
