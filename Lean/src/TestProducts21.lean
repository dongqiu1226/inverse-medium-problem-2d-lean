import MultiplierIdeal21

/-! Only products of exact chart tests with a compact spectral
profile enter the symbol theorem. Passing to arbitrary representatives
and to the microsupport uses the bounded multiplier ideal. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000


def TestProducts (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ g : ℝ × ℝ × ℝ → ℝ, (∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    ∀ z : ℝ, ContDiffAt ℝ ∞ g (u,v,z)) →
  ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 →
  (∀ u v z, z ∉ K → g (u,v,z) = 0) →
  (∀ j : ℕ, ∃ L : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    ∀ z ∈ K, ‖iteratedFDeriv ℝ j g (u,v,z)‖ ≤ L) →
  ∀ u v : ℕ → ℝ, (∀ n, u n ∈ Icc (0:ℝ) 1) → (∀ n, v n ∈ Icc (0:ℝ) 1) →
  ∀ C : Family (Waves ν), (∀ n j : ℕ, ∀ w ∈ S.D j,
    C n w = (g (u n,v n,((j:ℝ)+1/2)/k n):ℂ) • w) →
  ∀ φ s L, Supported M D φ s L →
    let R := fun n => (packed A p k φ s n).comp (C n)
    (∃ t, Represents A p S k R t) ∧
    ∀ b : ℂ, b = 0 ∨ b = 1 → ∀ W : Set PhasePt, IsOpen W → W ⊆ phaseOpen M D →
      (∀ᶠ n in atTop, ∀ y ∈ W, valueAt s n y = b ∧
        (b = 0 ∨ g (u n,v n,chartEnergy f y) = 1)) →
      ∀ x ∈ W, ∃ t, Represents A p S k R t ∧
        ∃ V : Set PhasePt, IsOpen V ∧ x ∈ V ∧ ∀ᶠ n in atTop, ∀ y ∈ V, valueAt t n y = b

theorem action_from_tests (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (prod : TestProducts A p S k) : CompactAction A p S k := by
  intro g hg K hK hpd hzero jets u v hu hv C hC Q hq
  let P := fun n => (Q n).comp (C n)
  let c := fun n j : ℕ => (g (u n,v n,((j:ℝ)+1/2)/k n):ℂ)
  obtain ⟨L,hL⟩ := jets 0
  have hc (n j) : ‖c n j‖ ≤ |L| := by
    let z := ((j:ℝ)+1/2)/k n
    change ‖(g (u n,v n,z):ℂ)‖ ≤ |L|
    rw [Complex.norm_real]
    by_cases hz : z ∈ K
    · simpa only [norm_iteratedFDeriv_zero] using (hL _ (hu n) _ (hv n) z hz).trans (le_abs_self _)
    rw [hzero _ _ _ hz,norm_zero]
    exact abs_nonneg _
  have act := prod g hg K hK hpd hzero jets u v hu hv C hC
  have hp : (calculus A p S k).admissible P := by
    obtain ⟨hm,s,φ,J,hs,hr⟩ := hq
    obtain ⟨t,ht⟩ := (act φ s J hs).1
    exact ⟨moderate_right hk hm (sampled_norm d hc hC),t,product_rep d hc hC hr ht⟩
  have step (b : ℂ) (hb : b = 0 ∨ b = 1) (x : PhasePt) (hx : x ∈ phaseOpen M D)
      (h : x ∈ Germ A p S k Q b) (W : Set PhasePt) (hw : W ∈ 𝓝 x)
      (h1 : ∀ᶠ n in atTop, ∀ y ∈ W, b = 0 ∨ g (u n,v n,chartEnergy f y) = 1) :
      x ∈ Germ A p S k P b := by
    obtain ⟨s,⟨φ,J,hs,hr⟩,O,ho,hxo,hval⟩ := h
    obtain ⟨U,huW,hoU,hxU⟩ := mem_nhds_iff.mp hw
    let R := (O ∩ U) ∩ phaseOpen M D
    have hop : IsOpen R := (ho.inter hoU).inter (phase_open p)
    have he : ∀ᶠ n in atTop, ∀ y ∈ R, valueAt s n y = b ∧
        (b = 0 ∨ g (u n,v n,chartEnergy f y) = 1) := by
      filter_upwards [hval,h1] with n hn hn' y hy
      exact ⟨hn y hy.1.1,hn' y (huW hy.1.2)⟩
    obtain ⟨t,ht,ht'⟩ := (act φ s J hs).2 b hb R hop inter_subset_right he x ⟨⟨hxo,hxU⟩,hx⟩
    exact ⟨t,product_rep d hc hC hr ht,ht'⟩
  refine ⟨hp,?_,?_⟩
  · intro x hx
    exact fun he => hx (step 0 (.inl rfl) x (confined A p S k P hp hx) he univ univ_mem
      (Eventually.of_forall fun _ _ _ => .inl rfl))
  intro x hx h1
  obtain ⟨W,hw,he⟩ := h1
  by_cases hx' : x ∈ phaseOpen M D
  · exact step 1 (.inr rfl) x hx' hx W hw (he.mono fun _ h y hy => .inr (h y hy))
  obtain ⟨_,⟨φ,J,hs,_⟩,O,_,hxo,hval⟩ := hx
  obtain ⟨n,hn⟩ := hval.exists
  exact False.elim (zero_ne_one ((hs.2.2.2.2.2.2.2.2 n x (fun hh => hx' (hs.2.2.2.2.1 hh))).symm.trans
    (hn x hxo)))

#print axioms action_from_tests
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
