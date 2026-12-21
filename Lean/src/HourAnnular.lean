import InxActualTail
import HourDVolume
import WFB3SharpAssembly

/- §5.8. Use the Fourier parity and Parseval calculation already carried
   out on the two signed samples. The input forward problem only needs to
   hold on the admissible class. In particular it need not be extended
   to a chosen solution on the space of all smooth coefficients. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff
open Helmholtz.Direct.Comparison Helmholtz.HourD Helmholtz.Radial
open Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.Optimality.AngularParity.Disk.LogTail
namespace Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Cut

theorem physical_source {H : Profile} (c : ClassicalFacts H) : SourceFormula H := by
  intro n hn k hk α u hu z
  have hn' : OriginalMedium n := ⟨hn.1.of_le (by simp),hn.2.1,fun x hx => hn.2.2 x hx.le⟩
  let G := fun y => freeKernel H k z y * defect n k u y
  have hs : InUnit G := by
    intro y hy
    unfold G
    rw [defect_unit hn' k u y hy,mul_zero]
  have hc := defect_continuous hn'.1.continuous k hu.1.1.continuous
  obtain ⟨L,hL⟩ := cap_unit hc
  have hi : Integrable G :=
    hs.lift ((kernel_unit c.nicholson c.relations hk z).mul_bdd hc.aestronglyMeasurable hL)
  have he : G =ᵐ[volume] (fun y => green H k ‖z-y‖ * (((n y-1:ℝ):ℂ)*u y)) := by
    have hne : ∀ᵐ y ∂(volume : Measure Plane), y ≠ z := by rw [ae_iff]; simp
    filter_upwards [hne] with y hy
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    rw [green,if_neg hd.ne',abs_of_pos (mul_pos hk hd)]
    unfold G freeKernel defect
    rw [norm_sub_rev y z,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  exact ⟨hi.congr he,(congrFun (c.lippmann n hn' k hk α u hu) z).trans (integral_congr_ae he)⟩

theorem measured_pair {H : Profile} (c : ClassicalFacts H)
    {A : Set Medium} {F : Forward} (hF : PhysicalMap A F) {N : ℕ} {a k : ℝ}
    (hs : ∀ s, basicGeometry (signedMedium N a s))
    (ha : ∀ s, signedMedium N a s ∈ A) (hk : 0 < k) :
    measured H k N a (dataPair F N a k) := by
  classical
  choose U hU using fun s => hF _ (ha s) k hk
  let u := fun s α x => U s x α
  have hu (s : Bool) (α : ℝ) :
      OutgoingSolution (signedMedium N a s) k α (u s α) ∧
      Pattern k (u s α-inc k α) (fun β => F (signedMedium N a s) k β α) := hU s α
  have hm (s : Bool) (α : ℝ) : MemLp (u s α) 2 μ :=
    disk_mem (hu s α).1.1.1.continuous
  let v (s : Bool) (α : ℝ) := (hm s α).toLp (u s α)
  have hv (s : Bool) (α : ℝ) : ∀ᵐ x ∂μ, v s α x=u s α x := (hm s α).coeFn_toLp
  have he (s : Bool) (α : ℝ) (z : Plane) :
      (u s α-inc k α) z = scattered H k N a v s α z :=
    disk_formula (physical_source c) (smooth_of_geometry (hs s)) hk (hu s α).1 (hv s α) z
  refine ⟨v,?_,?_⟩
  · intro s α
    filter_upwards [hv s α] with x hx
    change v s α x = inc k α x + scattered H k N a v s α x
    rw [hx,← he,Pi.sub_apply]
    abel
  · intro s β α
    have hh : scaledField H k N a v s β α = normalizedScatter k (u s α-inc k α) β := by
      funext ρ
      rw [scaledField,normalizedScatter,he]
    rw [hh]
    exact pattern_limit (hu s α).2 β
end Helmholtz.Direct.Acoustic

namespace Helmholtz.Simple
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Concentration.Angular (signedPolar polar_pairs)
open Helmholtz.Direct.Acoustic (measured_pair error_eq)

theorem physical_tail_small {H : Profile} {F : Forward} {l : ℕ} {β ε : ℝ}
    (c : ClassicalFacts H) (hF : Acoustic.ForwardProblem (smallClass l β ε) F)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    PaperTail (smallClass l β ε) F ((l:ℝ)+β) := by
  let m := (l:ℝ)+β
  obtain ⟨W,hW,hw⟩ := choose_data hF
  obtain ⟨B,E,hB,_,hpair⟩ := pair_admissible
  obtain ⟨A,hA,pairs⟩ := polar_pairs hm hb hv he
  let b := min A B
  have hpos : 0 < b := lt_min hA hB
  have hbB : |b| ≤ B := (abs_of_pos hpos).le.trans (min_le_right _ _)
  obtain ⟨d,hd,hs⟩ := pairs b hpos (min_le_left _ _)
  let C := logConstant 1 B
  have h₀ : (0:ℝ) < 2 := by norm_num
  have hh := choice_pos h₀ B C
  refine ⟨d * (choice 2 B C + (2:ℝ)⁻¹)^(-m),by positivity,?_⟩
  intro K δ hK hδ _
  let N := orderN 2 B C K δ
  let a := b / (N:ℝ)^m
  obtain ⟨hN,hlarge,hwide,_⟩ := cutoff_order h₀ hK hδ B C
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hm' : 2 ≤ m := by unfold m; linarith
  obtain ⟨u,hu,v,hv',hu',hv'',_,he'⟩ := hs N hN
  have eu : u.n = signedMedium N a false := by
    rw [hu']
    funext z
    simp [signedPolar,signedMedium,Concentration.Angular.medium,a,m,Real.rpow_neg hn.le,div_eq_mul_inv]
    rw [show -β + -(l:ℝ) = -((l:ℝ)+β) by ring,Real.rpow_neg hn.le]
    simp
  have ev : v.n = signedMedium N a true := by
    rw [hv'']
    funext z
    simp [signedPolar,signedMedium,Concentration.Angular.medium,a,m,Real.rpow_neg hn.le,div_eq_mul_inv]
    rw [show -β + -(l:ℝ) = -((l:ℝ)+β) by ring,Real.rpow_neg hn.le]
    simp
  have ha : ∀ i, signedMedium N a i ∈ media (smallClass l β ε) := by
    rintro (_|_)
    · exact ⟨u,hu,eu⟩
    · exact ⟨v,hv',ev⟩
  refine ⟨(u,v),⟨hu,hv'⟩,?_,?_⟩
  · intro k hk
    have hk' := zero_lt_one.trans_le hk.1
    have hdata := measured_pair c hW (hpair N hN m hm' b hbB).1 ha hk'
    change mismatch F u v k ≤ δ
    rw [hw.error hu hv' hk',eu,ev,error_eq]
    exact (measured_log c.relations c.nicholson c.hankel hB.le hN hlarge hm' hbB
      zero_lt_one hk.1 hk.2 hwide hdata).trans (loss_absorbed h₀ hK hδ B C)
  · change _ ≤ energyError u v
    rw [he',mul_assoc]
    exact mul_le_mul_of_nonneg_left (order_power h₀ hK hδ B C (by linarith : 0 ≤ m)) hd.le

end Helmholtz.Simple
end
