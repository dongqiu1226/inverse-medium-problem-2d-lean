import FinishCrossSphereWindow
import WFC0Window

/-! Feed the actual public statements of Lemmas 6.2 and 6.3 into the
Taylor argument, retaining the same disk inverse for both readouts. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone.Manuscript
open Helmholtz.Instability.P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
open Helmholtz.Data Helmholtz.Critical Helmholtz.Critical.WFC0
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
variable {ι : Type} (e : HilbertBasis ι ℂ (Waves arc))
    {M : P1Flow.Model ℂ} {F : ℝ → DiskOp} {B : ℂ → ℂ} {R : ℕ}

theorem OddWindow.pointwise (h : OddWindow M F R) :
    OddVariationsGoal R (commonScatter M F) (includeHS (Y:=Waves arc) e) := by
  intro J hJ A hA
  obtain ⟨C,N₀,hC,hN₀,H⟩ := h J hJ A hA
  refine ⟨C,N₀,hC,hN₀,?_⟩
  intro N hn k hk d hd hdR ho
  obtain ⟨jets,bdd,bound⟩ := H N hn d hd hdR ho e
  obtain ⟨_,_,he,_,hsize⟩ := jets k hk
  exact ⟨_,he,hsize.symm.le.trans ((le_csSup bdd (mem_image_of_mem _ hk)).trans bound)⟩

theorem GeneratorRange.for_taylor (h : GeneratorRange M F) :
    GeneratorGrowthGoal 1 (commonGenerator e M F) := by
  intro m
  obtain ⟨L,C,N₀,hC,hN₀,H⟩ := h m
  refine ⟨L,C,N₀,hC,hN₀,?_⟩
  intro N hn k hk b hb
  obtain ⟨_,_,_,_,_,_,_,z⟩ := H 1 N hn k hk b hb m le_rfl e
  exact z


#print axioms OddWindow.pointwise
#print axioms GeneratorRange.for_taylor
variable {T : Forward} {ε : ℝ}
theorem windows_from_public (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k) ∧ FreeSourceLaw k (F k))
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    (q : ℕ) (hq : 2 ≤ (q:ℝ)) {p : ℕ} (h : LensData (q^2) p)
    (ho : OddWindow (diskModel h.model) F (q^2)) (hg : GeneratorRange (diskModel h.model) F) :
    Windows h T ε q := by
  obtain ⟨κ,hκ,⟨basis⟩⟩ := arc_basis
  let : Countable κ := hκ
  let M := diskModel h.model
  obtain ⟨bg,hb,_⟩ := WFC1.disk_margin h
  have src : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k) :=
    fun k hk => ⟨(hf k hk).1,(hf k hk).2.1⟩
  have hq' : 2 ≤ q := by exact_mod_cast hq
  have hn : (2*q^2-1)+1 = 2*q^2 := by
    have : 1 ≤ q^2 := one_le_pow₀ (by omega)
    omega
  let : StarModule ℝ (Act (Waves arc)) := disk_star
  obtain ⟨L,hwin⟩ := window_from_variations (ideal basis) (ho.pointwise basis)
    (hg.for_taylor basis) hn hq (by norm_cast) (fun x : Pair ε => gap x) (err T)
  obtain ⟨N₀,_,hjoint⟩ := joint_slab basis M F bg hb hj hu src
  obtain ⟨N₁,hN₁,hprof⟩ := M.profile_margin bg hb
  refine ⟨L,?_⟩
  intro J hJ hJr hJL pair c hc hpair
  refine hwin J (Real.sqrt (2*π)) hJ hJr hJL (Real.sqrt_nonneg _) ?_ pair h.mass c hc ?_
  · obtain ⟨P₀,s,hP,hs,H⟩ := analytic_jets basis M F bg hb hj hu src (2*q^2) J
    refine ⟨P₀,s,hP,hs,?_⟩
    filter_upwards [H] with N hN
    intro k hk
    exact ⟨(hN k hk).1,fun j _ => (hN k hk).2 j⟩
  have ht := scale_tends (show 0 < (J:ℝ) by exact_mod_cast (by omega : 0 < J))
  filter_upwards [hpair,ht.eventually (eventually_ge_atTop N₀),
    ht.eventually (eventually_ge_atTop N₁)] with K hK hn₀ hn₁
  let N := scaleAt J (⌈K⌉₊ : ℝ)
  let a := Helmholtz.Critical.WFC0.amplitude h.mass q J (⌈K⌉₊ : ℝ)
  obtain ⟨hQ,⟨hm,hp⟩,hgap⟩ := hK
  refine ⟨hQ,hgap,?_⟩
  intro ha ha' k hk
  have hkl := (one_le_pow₀ (hN₁.trans hn₁)).trans hk.1
  have hav : |a| ≤ (3/2)*(N^3)⁻¹ := by
    change 0 < a at ha
    change a ≤ (N^3)⁻¹ at ha'
    rw [abs_of_pos ha]
    linarith only [ha,ha']
  have h₃ := forward_readout M N k (F k) a hkl (hf k hkl).2.1
    (hprof N hn₁ a hav) (hf k hkl).2.2 (transfer_profile (L:=h.model) _ _ hm)
    hT (pair ⌈K⌉₊).property.1.1
  have h₄ := forward_readout M N k (F k) (-a) hkl (hf k hkl).2.1
    (hprof N hn₁ (-a) (by rw [abs_neg];exact hav)) (hf k hkl).2.2
    (transfer_profile (L:=h.model) _ _ hp) hT (pair ⌈K⌉₊).property.2.1
  exact (hjoint N hn₀ k hkl).2 T _ _ a ha ha' h₃ h₄ (2*q^2-1)

#print axioms windows_from_public
end Helmholtz.Instability.P1HS.Cone.Manuscript
end



