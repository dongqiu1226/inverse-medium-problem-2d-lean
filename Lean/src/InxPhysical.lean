import InxMaterials

/-!
Paper Lemma 5.1. Data for the incident and observed directions are
parametrized by angles. The two point traces have the same free term,
taken as zero exactly at coincidence. Source synthesis integrates in
R dθ, whereas the far-field error uses ordinary arc length dθ on S¹.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.AngularHS

variable {M : ℝ} {n : Plane → ℝ}

def density (hm : 0 ≤ M) (hn : MaterialBound M n) : Bulk :=
  Classical.choose (material_operator hm hn)

def multiply (hm : 0 ≤ M) (hn : MaterialBound M n) : MapB :=
  Classical.choose (Classical.choose_spec (material_operator hm hn))

theorem density_spec (hm : 0 ≤ M) (hn : MaterialBound M n) :
    Values n (density hm hn) ∧ barField (density hm hn) = density hm hn ∧
    Multiplies (density hm hn) (multiply hm hn) ∧ ‖multiply hm hn‖ ≤ M :=
  Classical.choose_spec (Classical.choose_spec (material_operator hm hn))

def incidentSolve (hm : 0 ≤ M) (hn : MaterialBound M n)
    (k : ℝ) (R : MapB) (f : Bulk) :=
  f + (k:ℂ)^2 • R (multiply hm hn f)

def far (hm : 0 ≤ M) (hn : MaterialBound M n) (k : ℝ) (R : MapB) (β α : ℝ) :=
  farPrefactor k * (k:ℂ)^2 *
    ∫ z, turn (-k * projection β z) * material n z *
      incidentSolve hm hn k R (incoming unitDisk k α) z ∂unitDisk

theorem far_represents (hm : 0 ≤ M) (hn : MaterialBound M n) (k : ℝ) (R : MapB) :
    far hm hn k R = farProbe k (multiply hm hn) (correction k R (multiply hm hn)) := by
  obtain ⟨ha,_,hA,_⟩ := density_spec hm hn
  funext β α
  rw [far,farProbe,probe_integral k hA,mul_assoc]
  apply congrArg (fun w : ℂ ↦ farPrefactor k * ((k:ℂ)^2 * w))
  refine integral_congr_ae ?_
  filter_upwards [outgoing_value (ν := unitDisk) k β,ha] with z hz hw
  rw [hz,hw] <;> rfl

def freeTrace (H : Profile) (k r : ℝ) (β α : ℝ) :=
  if r • axis β = r • axis α then 0
  else pointKernel H k r β (r • axis α)

def near (hm : 0 ≤ M) (hn : MaterialBound M n) (H : Profile) (k r : ℝ)
    (R : MapB) (p : ℝ → Bulk) (β α : ℝ) :=
  freeTrace H k r β α + (k:ℂ)^2 *
    ∫ z, pointKernel H k r β z * material n z * incidentSolve hm hn k R (p α) z ∂unitDisk

theorem near_represents (hm : 0 ≤ M) (hn : MaterialBound M n)
    (H : Profile) (k r : ℝ) (R : MapB) {p : ℝ → Bulk}
    (hp : ∀ β, ∀ᵐ z ∂unitDisk, p β z = pointKernel H k r β z) :
    near hm hn H k r R p =
      pointProbe k (multiply hm hn) (correction k R (multiply hm hn)) p (freeTrace H k r) := by
  obtain ⟨ha,_,hA,_⟩ := density_spec hm hn
  funext β α
  rw [near,pointProbe,probe_integral k hA]
  apply congrArg (fun w : ℂ ↦ freeTrace H k r β α + (k:ℂ)^2 * w)
  refine integral_congr_ae ?_
  filter_upwards [hp β,ha] with z hz hw
  rw [hz,hw] <;> rfl

theorem free_example {k : ℝ} {H : Profile} {G : MapB} (hG : FreeGreen H k G) :
    MaterialBound 0 (fun _ ↦ 1) ∧ OutgoingVolume H k (fun _ ↦ 1) G := by
  refine ⟨⟨measurable_const,by simp,by simp⟩,?_⟩
  intro f
  simpa [material] using hG f

set_option maxHeartbeats 800000 in
/-- Physical statement of the operator estimate using the actual resolvent.
Only the cutoff budget, the volume equation and scalar radial identities
remain as inputs. The constant is independent of n, R and k. -/
theorem actual_synthesis {H : Profile} (d : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {r k₀ C₀ : ℝ} (hb : 1 < r) (hk₀ : 0 < k₀) (hc : 0 ≤ C₀) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ) (h₀ : k₀ ≤ k), InteriorGraf H k r →
      ∀ (n : Plane → ℝ) (hn : MaterialBound M n) (R : MapB),
      OutgoingVolume H k n R → ‖R‖ ≤ C₀/k →
      let p := source d h (inv_lt_one_of_one_lt₀ hb) (hk₀.trans_le h₀)
        (zero_lt_one.trans hb) (full_geometry hb)
      ∃ W : CircleSpace r →L[ℂ] Bulk,
        Synthesizes r (fun t ↦ (Real.sqrt k:ℂ) • incidentSolve hm hn k R (p t)) W ∧
        ‖W‖ ≤ C / Real.sqrt k := by
  obtain ⟨C,hC,hu⟩ := synthesis_uniform d h hRe hb hk₀ hc hm
  refine ⟨C,hC,?_⟩
  intro k h₀ hg n hn R hR hr
  have hk := hk₀.trans_le h₀
  obtain ⟨G,hG⟩ := unit_free d h hk
  have hG' := kernel_reciprocal d h hk hG
  obtain ⟨ha,hx,hA,hy⟩ := density_spec hm hn
  have he := resolve_kernel hk hG ha hA hR
  have hF := recovered_full hG' (symmetric_multiplier hA) he
  have hB : ‖full G (correction k R (multiply hm hn))‖ ≤ C₀/k := by rw [hF]; exact hr
  have hw := hu k h₀ hg (density hm hn) G (multiply hm hn) (correction k R (multiply hm hn))
    hG hA hx (recovered_eq he) hy hB
  have heq (p : ℝ → Bulk) : Wcol k (correction k R (multiply hm hn)) p =
      fun t ↦ (Real.sqrt k:ℂ) • incidentSolve hm hn k R (p t) := by
    funext t
    unfold Wcol incidentSolve
    rw [correction_apply]
  obtain ⟨W,hW,hL⟩ := hw
  rw [heq] at hW
  exact ⟨W,hW,hL⟩

def contrastMultiplication {m : Plane → ℝ}
    (hm : 0 ≤ M) (hn : MaterialBound M n) (ht : MaterialBound M m) :=
  multiply hm hn - multiply hm ht

theorem contrast_evaluation {m : Plane → ℝ}
    (hm : 0 ≤ M) (hn : MaterialBound M n) (ht : MaterialBound M m) (u : Bulk) :
    ∀ᵐ z ∂unitDisk, contrastMultiplication hm hn ht u z =
      ((n z - m z : ℝ):ℂ) * u z := by
  obtain ⟨ha,_,hA,_⟩ := density_spec hm hn
  obtain ⟨hb,_,hB,_⟩ := density_spec hm ht
  filter_upwards [ha,hb,diff_mult hA hB u,Lp.coeFn_sub (density hm hn) (density hm ht)]
    with z hv hw hd hs
  rw [contrastMultiplication,hd,hs,Pi.sub_apply,hv,hw,material,material]
  push_cast
  ring

/-- Physical statement of TeX 1451 and 1453. Two admissible real indices
and their actual volume resolvents share a single k and one measurement.
Any realizations of the two synthesis maps give the same HS bound. -/
theorem actual_transfer {H : Profile} (d : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    {r k₀ C₀ : ℝ} (hb : 1 < r) (hk₀ : 0 < k₀) (hc : 0 ≤ C₀) (hm : 0 ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ E : ℝ, 0 < E ∧
      ∀ (k : ℝ) (h₀ : k₀ ≤ k), InteriorGraf H k r →
      ∀ (n m : Plane → ℝ) (hn : MaterialBound M n) (ht : MaterialBound M m) (R Q : MapB),
      OutgoingVolume H k n R → OutgoingVolume H k m Q →
      ‖R‖ ≤ C₀/k → ‖Q‖ ≤ C₀/k →
      let p := source d h (inv_lt_one_of_one_lt₀ hb) (hk₀.trans_le h₀)
        (zero_lt_one.trans hb) (full_geometry hb)
      let F := pairData (far hm hn k R) (far hm ht k Q)
      let P := pairData (near hm hn H k r R p) (near hm ht H k r Q p)
      c * arcError F ≤ Real.sqrt (k * boundaryErrorSq r P) ∧
      Real.sqrt (k * boundaryErrorSq r P) ≤ C * arcError F + E * k^(-D) * contrastL2 n m ∧
      ∀ W₁ W₂ : CircleSpace r →L[ℂ] Bulk,
        Synthesizes r (fun t ↦ (Real.sqrt k:ℂ) • incidentSolve hm hn k R (p t)) W₁ →
        Synthesizes r (fun t ↦ (Real.sqrt k:ℂ) • incidentSolve hm ht k Q (p t)) W₂ →
        let T := sandwiched W₁ (contrastMultiplication hm hn ht) W₂
        FiniteHS T ∧ hsNorm T ≤
          C * k^(-(3:ℝ)/2) * arcError F + E * k^(-D) * contrastL2 n m := by
  obtain ⟨c,C,hc',hC,hD'⟩ := transfer_and_star d h hRe hb hk₀ hc hm
  refine ⟨c,C,hc',hC,?_⟩
  intro D hD
  obtain ⟨E,hE,hu⟩ := hD' D hD
  refine ⟨E,hE,?_⟩
  intro k h₀ hg n m hn ht R Q hR hQ hr hq
  have hk := hk₀.trans_le h₀
  have hb' := zero_lt_one.trans hb
  have h₁ := inv_lt_one_of_one_lt₀ hb
  let p := source d h h₁ hk hb' (full_geometry hb)
  have hp := source_value d h h₁ hk hb' (full_geometry hb)
  have hpc : Continuous p :=
    (expanded_source d h (by positivity) h₁ hk hb' (full_geometry hb) hg).1
  obtain ⟨G,hG⟩ := unit_free d h hk
  have hG' := kernel_reciprocal d h hk hG
  obtain ⟨ha,hx,hA,hy⟩ := density_spec hm hn
  obtain ⟨hz,_,hB,hw⟩ := density_spec hm ht
  have he := resolve_kernel hk hG ha hA hR
  have hf := resolve_kernel hk hG hz hB hQ
  have hF := recovered_full hG' (symmetric_multiplier hA) he
  have hP := recovered_full hG' (symmetric_multiplier hB) hf
  obtain ⟨hL,hU,hS⟩ := hu k h₀ hg _ _ G _ _ _ _ (freeTrace H k r) hG hA hB hx
    (recovered_eq he) (recovered_eq hf) hy hw (by rw [hF]; exact hr) (by rw [hP]; exact hq)
  dsimp only
  rw [far_represents hm hn,far_represents hm ht,near_represents hm hn H k r R hp,
    near_represents hm ht H k r Q hp,← actual_distance hn ht ha hz]
  refine ⟨hL,hU,?_⟩
  intro W₁ W₂ hW hY
  have hW' : Synthesizes r (Wcol k (correction k R (multiply hm hn)) p) W₁ := hW
  have hY' : Synthesizes r (Wcol k (correction k Q (multiply hm ht)) p) W₂ := hY
  obtain ⟨hT,hT'⟩ := star_hs hb' hpc hW' hY' (contrastMultiplication hm hn ht)
  exact ⟨hT,hT'.trans hS⟩

#print axioms density_spec
#print axioms far_represents
#print axioms near_represents
#print axioms free_example
#print axioms actual_synthesis
#print axioms contrast_evaluation
#print axioms actual_transfer

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
