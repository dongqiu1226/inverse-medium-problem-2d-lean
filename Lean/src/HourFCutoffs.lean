import HourFCalculus
import HourFTargets

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Choose the nested cutoffs in their required order. First cover
the compact backwards tube. Only then select the target neighbourhood
and invoke Egorov. The output observer is inserted afterwards. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {«λ₀» : ℝ} {k : ℕ → ℝ} {C J : Family E}
    {A : Op ℂ LocalOp} {M : Model ℂ} {bg : M.Background}
    {D G K : Set ℂ} {H : Set PhasePt} {f : ℂ → Triple} {Ψ : MicrolocalClass E}
    {L : Atlas S M bg «λ₀» D f}

theorem localized_inside (ht : ∀ m, 0 < scale k m) (ho : IsOpen G) (hd : G ⊆ D)
    (law : LocalityLaw D k L.read Ψ) (hJ : Ψ.admissible J)
    (hs : Ψ.support J ⊆ phaseOpen M G) :
    SupportedInside G (scale k) L.lift J := by
  intro g hm hr
  refine law G ho hd J hJ (fun _ hx => (hs hx).1) (fun n => L.lift (g n))
    (mod_apply ht L.lift hm) ?_
  intro φ hφ hc hh
  have he (n : ℕ) : spatial φ (L.read (L.lift (g n))) = spatial φ (g n) :=
    spatial_eq (hh.trans hd) (L.restriction _)
  simp_rw [he]
  exact hr φ hφ hc hh

theorem localize_observer (ht : ∀ m, 0 < scale k m)
    (hK : IsCompact K) (hd : K ⊆ D)
    (law : LocalCalculus A S M «λ₀» D k L.read Ψ)
    (hC : Band S «λ₀» k C) (hJ : Ψ.admissible J) (hH : H ⊆ Ψ.core J)
    (hs : ∀ x ∈ H, M.Char x) : Captures A M (scale k) K H L.read J C := by
  intro w hm hu hx R hR ho
  obtain ⟨hQ,hcore⟩ := law.functional C hC J hJ
  obtain ⟨φ,hφ,hr⟩ := law.localization K hK hd _ hQ w hm hu
    (fun x hy hz => hcore _ (hH (hx x hy hz)) (hs x (hx x hy hz)))
  let Z := fun n => L.read (w n - J n (C n (w n)))
  have he (n : ℕ) : R n (L.read (w n) - L.read (J n (C n (w n)))) =
      R n (spatial φ (Z n)) := by
    rw [← map_sub]
    apply ho n
    filter_upwards [pointwise_ae area (value φ) (Z n)] with x h
    intro hz
    change Z n x = spatial φ (Z n) x
    rw [spatial,h]
    simp [value,hφ _ hz]
  simp_rw [he]
  exact rapid_product ht hR hr (fun n => (R n).le_opNorm _)

def CalculusOn (A : Op ℂ LocalOp) (S : SphereChart E) (M : Model ℂ)
    («λ₀» : ℝ) (D : Set ℂ) (read : E →L[ℂ] Waves area) :=
  ∀ k : ℕ → ℝ, (∀ m, 1 ≤ k m) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
    ∃ Ψ : MicrolocalClass E, LocalCalculus A S M «λ₀» D k read Ψ

set_option maxHeartbeats 2800000 in
theorem assemble_cutoffs (m : MultiplierTheorem S) («hλ» : 0 < «λ₀»)
    (laws : CalculusOn A S M «λ₀» D L.read) : RoundCalculus A S M «λ₀» D L.lift L.read := by
  constructor
  intro lee G K H T ho hd hK hg hH hbase hT hb k hk ha hz
  obtain ⟨Ψ,law⟩ := laws k hk ha hz
  obtain ⟨C,hC,hm,hfin⟩ := make_band m «hλ» hk
  have ht (n : ℕ) : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  have hD : phaseOpen M G ⊆ phaseOpen M D := fun _ hx => ⟨hd hx.1,hx.2⟩
  have hh : H ⊆ phaseOpen M G := by
    intro x hx
    refine ⟨hg (hbase x hx),?_⟩
    rw [radial_char bg (hb x hx).1]
    norm_num
  obtain ⟨B,hB,hcore,hsB⟩ := law.standard.cutoff (backwardSet M lee «λ₀» T H) (phaseOpen M G)
    (backward_compact bg hH) (phase_open bg ho) (backward_inside bg «hλ» hb) hD
  obtain ⟨W,hW,h₁,h₂,h₃⟩ := path_neighbourhood bg «hλ» hT ho hH hh
    (law.standard.core_open B hB) hcore
  obtain ⟨J,hJ,h₄,h₅⟩ := law.standard.cutoff H W hH hW h₁ (h₂.trans hD)
  obtain ⟨B',Z,ε,hB',hsB',hZ,hε,hell⟩ := law.elliptic (phaseOpen M G)
    (phase_open bg ho) hD B hB hsB
  obtain ⟨η,hη,hη₀,hsep⟩ := law.egorov T hT C hC J B hJ hB (fun x hx => h₃ x (h₅ hx))
  exact ⟨C,B,B',J,Z,ε,η,hfin,hm,law.standard.bounded J hJ,
    localize_observer (L:=L) ht hK (hg.trans hd) law hC hJ h₄ (fun x hx => (hb x hx).1),
    localized_inside (L:=L) ht ho hd law.locality hB' hsB',hZ,hε,hell,hη,hη₀,hsep⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
