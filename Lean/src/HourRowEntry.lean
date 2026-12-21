import HourDiagonal
import HourDEscape
import HourCommon

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.HourD Helmholtz.Main Helmholtz.WaveWindow.Control
open Helmholtz.Data (Medium energyError Forward)
open Helmholtz.Concentration.Virial
open Helmholtz.Nontrapping.PhysicalPrior
namespace Helmholtz.Nontrapping.ShellGain
open LongChain
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (circleBasis)

def close (δ : ℝ) (p : MediumPair) : Prop := C1Close p.1.n p.2.n δ

def nearClass (S : Set Medium) (δ : ℝ) (p : MediumPair) :=
  p.1 ∈ S ∧ p.2 ∈ S ∧ close δ p

theorem near_from_energy {S : Set Medium} (geo : Geometry S) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ u ∈ S, ∀ v ∈ S, energyError u v ≤ t → close δ (u,v) := by
  by_contra! h
  let t := fun i : ℕ => 1/((i:ℝ)+1)
  choose u hu v hv he hbad using fun i => h (t i) (by unfold t; positivity)
  obtain ⟨φ,m,hφ,hm,h₁⟩ := sublimits geo u hu
  obtain ⟨ψ,n,hψ,hn,h₂⟩ := sublimits geo (v ∘ φ) (fun i => hv _)
  have h₃ := h₁.restrict hψ
  have ht : Tendsto (fun i => energyError (u i) (v i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) he tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : m = n := same_limit (u := u ∘ φ ∘ ψ) (v := v ∘ φ ∘ ψ)
    hm.continuous hn.continuous h₃ h₂ (ht.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  subst n
  obtain ⟨i,hi,hj⟩ := ((h₃ _ (half_pos hd)).and (h₂ _ (half_pos hd))).exists
  apply hbad (φ (ψ i))
  intro x
  obtain ⟨h₄,h₅⟩ := hi x
  obtain ⟨h₆,h₇⟩ := hj x
  change |(v (φ (ψ i))).n x - m x| ≤ δ/2 at h₆
  change ‖fderiv ℝ (v (φ (ψ i))).n x - fderiv ℝ m x‖ ≤ δ/2 at h₇
  constructor
  · exact (abs_sub_le _ (m x) _).trans (by rw [abs_sub_comm (m x)]; linarith)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ m x) _).trans
      (by rw [norm_sub_rev (fderiv ℝ m x)]; linarith)

theorem near_threshold {S : Set Medium} (geo : Geometry S) {δ s P : ℝ} (hd : 0 < δ)
    (hs : 2 ≤ s) (pr : Priors S s P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ S, ∀ v ∈ S,
      negativeNorm (mediumProfile u v) < ε → nearClass S δ (u,v) := by
  obtain ⟨t,ht,h⟩ := near_from_energy geo hd
  obtain ⟨ε,he,he'⟩ := energy_threshold hs pr ht
  exact ⟨ε,he,fun u hu v hv hh => ⟨hu,hv,h u hu v hv (he' u hu v hv hh)⟩⟩

/-- The unproved propagation and angular decomposition steps are kept in
   view together. No estimates for separated media are requested. -/
def RowInputs (S : Set Medium) (F : Forward) : Prop :=
  ∃ (e : ℕ → CircleL2) (U : AngularFamily) (T : ℝ → Op) (ℓ : ℝ → ℂ)
    (δ a b H d : ℝ), circleBasis e ∧ 0 < δ ∧ SymbolOf T (fun ξ => ℓ ‖ξ‖) ∧
    AnnularShell ℓ ∧ 0 < a ∧ a < b ∧ 0 < H ∧ 0 < d ∧
    Auxiliary T (fun i v => nearClass S δ i ∧ realTest v) qNorm U.error a b H d ∧
    FieldWindow S F U (nearClass S δ) a b

theorem from_rows {S : Set Medium} {F : Forward} {H : Radial.Profile} {s P : ℝ}
    (c : ClassicalFacts H) (geo : Geometry S) (f : Acoustic.ForwardProblem S F)
    (hs : 2 ≤ s) (hp : 0 ≤ P) (pr : Priors S s P) (r : RowInputs S F) :
    Nonempty (RadialBlocks S F) := by
  obtain ⟨e,U,T,ℓ,δ,a,b,M,d,he,hd,hT,hℓ,ha,hab,hM,hd',aux,hw⟩ := r
  obtain ⟨ε,hε,hnear⟩ := near_threshold geo hd hs pr
  obtain ⟨_,_,_,_,_,hdiff,_⟩ := geo
  obtain ⟨x,_⟩ := radial_from_rows he U hε hnear hT hℓ ha hab hM hd' aux hw hs hp pr
    (fun u hu => forward_continuous c f hu (hdiff u hu).1)
  exact ⟨x⟩

variable {S : Set Medium} {F : Forward} {H : Radial.Profile}
  {k₀ K₀ α a b M : ℝ}

theorem stability_c11 (hk : 0 < k₀) (hK : k₀ < K₀) (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u) (hn : Escapes S)
    (o : OpticalFacts) (c : ClassicalFacts H) (f : Acoustic.ForwardProblem S F)
    (r : RowInputs S F) : WindowConclusion S F k₀ K₀ α 2 (4/5) 2 := by
  have g := geometry_c11 o ha hb hM hp hn
  obtain ⟨z⟩ := from_rows c g f (s := 2) (P := 3*ballCost M) le_rfl
    (by unfold ballCost; positivity) (fun _ hu _ hv => prior_c11 hM (hp _ hu) (hp _ hv)) r
  exact physical_c11 hk hK hα hα' hM hp c g f z

theorem stability_h52 (hk : 0 < k₀) (hK : k₀ < K₀) (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, Sobolev (5/2) M u) (hn : Escapes S)
    (o : OpticalFacts) (c : ClassicalFacts H) (f : Acoustic.ForwardProblem S F)
    (r : RowInputs S F) : WindowConclusion S F k₀ K₀ α (5/2) (3/4) (3/2) := by
  have g := geometry_h52 o ha hb hM hp hn
  obtain ⟨z⟩ := from_rows c g f (s := 5/2) (P := 2*M) (by norm_num)
    (by positivity) (fun _ hu _ hv => prior_pair (hp _ hu) (hp _ hv)) r
  exact physical_h52 hk hK hα hα' hM hp c g f z

end Helmholtz.Nontrapping.ShellGain
end
