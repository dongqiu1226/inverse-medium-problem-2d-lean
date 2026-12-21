import WFC0Levels
import WFC1Odd
import WFC2Window

/-! TeX 2296–2302, 2509–2515, 2586–2614. One disk free resolvent
and one HS basis for both lemmas. LocalWindow remains an original
project obligation and is deliberately separate from the named inputs. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical.WFC0
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

structure AnalyticInputs (F : ℝ → DiskOp) (B : ℂ → ℂ)
    (e : OrthonormalBasis (Fin 2) ℝ ℂ) (A : Op ℂ (Act (Waves area)))
    (P D : CompOp ℂ (Act (Waves area))) : Prop where
  left : LeftEstimate e A P
  right : RightEstimate e A D
  zero : ZeroEstimate A
  test : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A
  position : Position area coordinates A
  definitions : WeylDefinitions A P D
  outgoing : Hankel.Outgoing B
  normalized : Normalized B
  fundamental : Fundamental B
  source : ∀ k : ℝ, 1 ≤ k →
    Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k)
  free : ∀ k : ℝ, 1 ≤ k → FreeSourceLaw k (F k)

variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    {F : ℝ → DiskOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ}
    {A : Op ℂ (Act (Waves area))} {P D : CompOp ℂ (Act (Waves area))}
    {ε : ℝ} {T : Forward}

include basis lee in
set_option maxHeartbeats 3600000 in
theorem actual_windows (ai : AnalyticInputs F B e A P D)
    (hT : Acoustic.ForwardProblem {n | Helmholtz.Critical.small actual ε n} T)
    (q : ℕ) (hq : 2 ≤ (q:ℝ)) {p : ℕ} (h : LensData (q^2) p)
    (localData : ∃ (W : Op ℂ LocalOp) (s : Bool → Slice ℂ), WFC1.LocalWindow h F W s) :
    Windows h T ε q := by
  obtain ⟨W,s,hw⟩ := localData
  have odd := WFC1.odd_on_disk basis h F W s ai.fundamental ai.source hw
  obtain ⟨bg,hb,_⟩ := WFC1.disk_margin h
  have hq' : 2 ≤ q := by exact_mod_cast hq
  have hn : (2*q^2-1)+1 = 2*q^2 := by
    have : 1 ≤ q^2 := one_le_pow₀ (by omega)
    omega
  obtain ⟨L,hL⟩ := physical_window basis (diskModel h.model) F lee e A P D
    (fun x : Pair ε => x.val.1) (fun x : Pair ε => x.val.2)
    bg hb ai.left ai.right ai.zero ai.test ai.position ai.definitions
    ai.outgoing ai.normalized ai.fundamental ai.source ai.free hT hn hq (by norm_cast) odd
  refine ⟨L,?_⟩
  intro J hJ hr hL' pair c hc hpair
  refine hL J hJ hr hL' pair h.mass c hc ?_
  filter_upwards [hpair] with K hk
  obtain ⟨hm,⟨hp,hn'⟩,hg⟩ := hk
  exact ⟨hm,hg,(pair ⌈K⌉₊).property.1.1,(pair ⌈K⌉₊).property.2.1,
    transfer_profile (L:=h.model) _ _ hp, transfer_profile (L:=h.model) _ _ hn'⟩

#print axioms actual_windows
end Helmholtz.Instability.P1HS.Cone
end
