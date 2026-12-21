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

/-! Apply the pseudodifferential estimates to both graph components
and compose the final cut-off with the actual observation. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t N k : ℕ → ℝ} {«λ₀» : ℝ} {S : SphereChart E} {A : Op ℂ LocalOp}
    {u v : ℕ → Waves area} {R : ℕ → Read} {B C J : Family E}
    {M : Model ℂ} {D G K : Set ℂ} {H : Set (ℂ × ℂ)}
    {f : ℂ → Triple} {bg : M.Background} {w d e P : ℕ → E}
    {η : ℕ → ℝ}

def measureAfter (R : ℕ → Read) (read : E →L[ℂ] Waves area) (J : Family E) :=
  fun m => (R m).comp (read.comp (J m))

def offCost (R : ℕ → Read) (read : E →L[ℂ] Waves area) (η : ℕ → ℝ) :=
  fun m => (‖R m‖ * ‖read‖) * η m

theorem separated_after (read : E →L[ℂ] Waves area) (R : ℕ → Read)
    (hs : ∀ m, Separated S.U (C m) (B m) (J m) (η m)) (m : ℕ) :
    Separated S.U (C m) (B m) (measureAfter R read J m) (offCost R read η m) := by
  intro s hs' z
  let y := J m (S.U s (C m (z - B m z)))
  have hy : ‖y‖ ≤ η m * ‖z‖ := hs m s hs' z
  change ‖R m (read y)‖ ≤ (‖R m‖ * ‖read‖) * η m * ‖z‖
  rw [mul_assoc,mul_assoc]
  exact ((R m).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((read.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) (norm_nonneg _))

theorem graph_growth (mesh : Mesh N k) (hw : Moderate (scale k) w)
    (hp : Moderate (scale k) P) (he : ∀ n, SpectralSquare «λ₀» (w n) (e n) (P n))
    (hd : ∀ n, ‖d n‖ ≤ 2*‖e n‖) : Moderate (scale k) d := by
  have hm (c : ℂ) (z : ℕ → E) (hz : Moderate (scale k) z) :
      Moderate (scale k) (fun n => c • z n) :=
    mod_product mesh.pos (mod_const _ c) hz (fun n => (norm_smul _ _).le)
  have hE : Moderate (scale k) e := by
    have hh : e = fun n => (((«λ₀»^2:ℝ)⁻¹:ℝ):ℂ) • P n + (1/4:ℂ) • w n := funext he
    rw [hh]
    exact mod_sum mesh (hm _ _ hp) (hm _ _ hw)
  exact mod_dom (mod_mul mesh.pos (mod_const _ 2) (mod_norm hE))
    (fun n => (hd n).trans (le_abs_self _))

theorem observer_errors (L : Atlas S M bg «λ₀» D f)
    (hc : Captures A M t K H L.read J C) (hR : Moderate t R)
    (ho : ∀ m, Observes K (R m)) (hw : Moderate t w)
    (hu : LocalSolution M K t (fun n => L.read (w n)))
    (hr : ∀ x ∈ WF A t (fun n => L.read (w n)), x.1 ∈ K → x ∈ H)
    (he : ∀ n, ∀ᵐ x ∂area, coordinates x ∈ K → L.read (w n) x = u n x) :
    Negligible t (fun m => R m (u m) - measureAfter R L.read J m (C m (w m))) := by
  have hh := hc _ hw hu hr R hR ho
  have heq (m : ℕ) : R m (L.read (w m)) = R m (u m) := ho m _ _ (he m)
  simp only [map_sub,heq] at hh
  exact hh

theorem near_graph (mesh : Mesh N k) (L : Atlas S M bg «λ₀» D f)
    (hv : Moderate (scale k) v) (hu : Moderate (scale k) u)
    (hconf : ∀ m, Confined D (v m) ∧ Confined D (u m))
    (hweak : ∀ m, ∀ φ : SmoothPlane, inner ℂ (freeTrace (scale k m) φ) (v m) =
      inner ℂ (projectSmooth φ) (u m))
    (hres : RapidOn G (scale k) (fun m => helmholtz (k m) (v m)
        (physicalLap M bg (k m) (v m) (u m))))
    («hλ» : 0 < «λ₀») {B' : Family E} {Z ε : ℕ → ℝ}
    (hs : SupportedInside G (scale k) L.lift B') (hZ : Moderate (scale k) Z)
    (hε : Negligible (scale k) ε)
    (he : ∀ m, Elliptic S.D (B m) (B' m) (parameter «λ₀» (k m)) (Z m) (ε m)) :
    ∃ d e : ℕ → E, (∀ m, Graph S.D (L.lift (v m)) (d m)) ∧
      (∀ m, Graph S.D (d m) (e m)) ∧
      Moderate (scale k) (fun m => Sphere.defect (parameter «λ₀» (k m)) (L.lift (v m)) (d m)) ∧
      Negligible (scale k) (fun m => B m
        (Sphere.defect (parameter «λ₀» (k m)) (L.lift (v m)) (d m))) := by
  choose d e hw hd hh hn using fun m => L.square (k m)
    (zero_lt_one.trans_le (mesh.large m)) (v m) (u m) (hconf m).1 (hconf m).2 (hweak m)
  let y := fun m => physicalLap M bg (k m) (v m) (u m)
  have hy : Moderate (scale k) y :=
    mod_scaled mesh (mod_op mesh.pos (mod_sum mesh hu hv) (spatial (inverseIndex M bg)))
  have hm := mod_apply mesh.pos L.lift hv
  have hp := mod_apply mesh.pos L.lift hy
  have hD := mod_defect mesh «hλ» hm (graph_growth mesh hm hp hh hn)
  have hr := hs _ (hy.sub (mod_scaled mesh hv) mesh.pos mesh.upper) hres
  have hr' : Negligible (scale k) (fun m =>
      B' m (helmholtz (k m) (L.lift (v m)) (L.lift (y m)))) := by
    simpa only [helmholtz,map_sub,map_smul] using hr
  exact ⟨d,e,hw,hd,hD,rapid_near mesh hw hd hh he hZ hε hD hr'⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
