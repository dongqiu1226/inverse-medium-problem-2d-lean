import InxCompress

/-!
Paper Lemma 5.1 with the actual family and cutoffs of Lemma 2.2.
The identity at k>0 for the free outgoing Helmholtz kernel and the
first resolvent identity are separated from all uniform estimates.

The radial formulas cited in TeX 513–518, 537–543 and 3303 are from
F. W. J. Olver and L. C. Maximon, Bessel functions, NIST DLMF,
Chapter 10, §10.23 and Eq. 10.9.30. The K₀ Laplace integral used in
the latter is an additional classical identity. Its independent audit
is pending. For the local outgoing potential the source cited by the
paper at line 3273 is D. Colton and R. Kress, Inverse Acoustic and
Electromagnetic Scattering Theory, 4th ed., DOI 10.1007/978-3-030-30351-8.
The precise 2D version and its hypotheses remain to be checked.
No uniform bound is imported from that source.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.AngularHS

abbrev Family := Set (Plane → ℝ)
abbrev FamilyR := (Plane → ℝ) → ℝ → WholeMap

def Supported (f : WholeSpace) : Prop :=
  ∀ᵐ y : Plane, y ∉ ballOne → f y = 0

/-- Free outgoing potential on B₁, for arbitrary spatial forcing there.
Both cutoffs act as the identity on the unit disk. -/
def FreeSourceFormula (H : Profile) (k : ℝ) (F : WholeMap) : Prop :=
  ∀ f, Supported f → ∀ᵐ z ∂unitDisk,
    (k:ℂ)^2 * F f z = ∫ y, green H k ‖z-y‖ * f y ∂unitDisk

/-- The source obtained from the differential equation by moving the
zeroth order contrast term to the right. No kernel estimates occur. -/
def FirstResolvent (k : ℝ) (n : Plane → ℝ) (F R : WholeMap) : Prop :=
  ∀ f, Supported f → ∃ g, Supported g ∧
    (∀ᵐ y ∂unitDisk, g y = f y + (k:ℂ)^2 * (material n y * R f y)) ∧
    ∀ᵐ z ∂unitDisk, R f z = F g z

theorem representation_of_free {H : Profile} {k : ℝ}
    {n : Plane → ℝ} {F R : WholeMap}
    (h : FreeSourceFormula H k F) (hr : FirstResolvent k n F R) :
    LocalGreenRepresentation H k n R := by
  intro f hf
  obtain ⟨g,hg,he,hu⟩ := hr f hf
  filter_upwards [h g hg,hu] with z hz hw
  rw [hw,hz]
  refine integral_congr_ae ?_
  filter_upwards [he] with y hy
  rw [hy]

theorem family_budgets {A : Family} (ha : A.Nonempty)
    {R : FamilyR} {M k₀ C₀ : ℝ} (hk₀ : 0 < k₀)
    (hn : ∀ n ∈ A, MaterialBound M n)
    (hb : Helmholtz.Direct.Cut.ResolventBound A R k₀ C₀) :
    0 ≤ M ∧ 0 ≤ C₀ := by
  obtain ⟨n,h⟩ := ha
  have hm := (abs_nonneg _).trans ((hn n h).2.1 0)
  have hc := (norm_nonneg _).trans (hb n h k₀ le_rfl)
  exact ⟨hm,by simpa using (le_div_iff₀ hk₀).mp hc⟩

theorem compressed_family {A : Family} {R : FamilyR} {F : ℝ → WholeMap}
    {H : Profile} {k₀ C₀ : ℝ}
    (hb : Helmholtz.Direct.Cut.ResolventBound A R k₀ C₀)
    (hf : ∀ k : ℝ, k₀ ≤ k → FreeSourceFormula H k (F k))
    (hr : ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k → FirstResolvent k n (F k) (R n k)) :
    ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k →
      OutgoingVolume H k n (compress (R n k)) ∧ ‖compress (R n k)‖ ≤ C₀/k :=
  fun n hn k hk ↦
    ⟨local_outgoing (representation_of_free (hf k hk) (hr n hn k hk)),
      family_compress hb n hn k hk⟩

/-- Joint family statement for all three claims of TeX 1449–1454.
R is a single family, fixed before the media, frequency and tail order.
The arguments containing the physical data are defined in InxPhysical.
The cutoff estimate is the named upstream result in Lemma 2.2. -/
theorem family_synthesis_transfer {A : Family} (ha : A.Nonempty)
    {R : FamilyR} {F : ℝ → WholeMap} {M r k₀ C₀ : ℝ}
    (hr : 1 < r) (hk₀ : 0 < k₀)
    (hn : ∀ n ∈ A, MaterialBound M n)
    (hb : Helmholtz.Direct.Cut.ResolventBound A R k₀ C₀)
    {H : Profile} (d : Relations H) (h : Nicholson H)
    (hRe : ∀ t : ℝ, 0 < t → (H 0 t).re = (bessel 0 t).re)
    (hG : ∀ k : ℝ, k₀ ≤ k → InteriorGraf H k r)
    (hf : ∀ k : ℝ, k₀ ≤ k → FreeSourceFormula H k (F k))
    (hR : ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k → FirstResolvent k n (F k) (R n k)) :
    let hm := (family_budgets ha hk₀ hn hb).1
    let P := fun (k : ℝ) (hk : k₀ ≤ k) ↦ source d h (inv_lt_one_of_one_lt₀ hr)
      (hk₀.trans_le hk) (zero_lt_one.trans hr) (full_geometry hr)
    let wave := fun n (ha : n ∈ A) k (hk : k₀ ≤ k) t ↦
      (Real.sqrt k:ℂ) • incidentSolve hm (hn n ha) k (compress (R n k)) (P k hk t)
    ∃ L c C : ℝ, 0 < L ∧ 0 < c ∧ 0 < C ∧
    (∀ n, ∀ h₁ : n ∈ A, ∀ k : ℝ, ∀ hk : k₀ ≤ k,
      ∃ W : CircleSpace r →L[ℂ] Bulk,
        Synthesizes r (wave n h₁ k hk) W ∧ ‖W‖ ≤ L / Real.sqrt k) ∧
    ∀ D : ℝ, 0 < D → ∃ E : ℝ, 0 < E ∧
    ∀ n, ∀ h₁ : n ∈ A, ∀ m, ∀ h₂ : m ∈ A, ∀ k : ℝ, ∀ hk : k₀ ≤ k,
      let U := compress (R n k)
      let V := compress (R m k)
      let f := pairData (far hm (hn n h₁) k U) (far hm (hn m h₂) k V)
      let p := pairData (near hm (hn n h₁) H k r U (P k hk))
        (near hm (hn m h₂) H k r V (P k hk))
      c * arcError f ≤ Real.sqrt (k * boundaryErrorSq r p) ∧
      Real.sqrt (k * boundaryErrorSq r p) ≤
        C * arcError f + E * k^(-D) * contrastL2 n m ∧
      ∀ W₁ W₂ : CircleSpace r →L[ℂ] Bulk,
        Synthesizes r (wave n h₁ k hk) W₁ → Synthesizes r (wave m h₂ k hk) W₂ →
        let T := sandwiched W₁ (contrastMultiplication hm (hn n h₁) (hn m h₂)) W₂
        FiniteHS T ∧ hsNorm T ≤
          C * k^(-(3:ℝ)/2) * arcError f + E * k^(-D) * contrastL2 n m := by
  obtain ⟨hm,hc⟩ := family_budgets ha hk₀ hn hb
  obtain ⟨L,hL,hW⟩ := actual_synthesis d h hRe hr hk₀ hc hm
  obtain ⟨c,C,hc',hC,hT⟩ := actual_transfer d h hRe hr hk₀ hc hm
  have hx := compressed_family hb hf hR
  refine ⟨L,c,C,hL,hc',hC,?_,?_⟩
  · intro n h₁ k hk
    obtain ⟨he,hu⟩ := hx n h₁ k hk
    exact hW k hk (hG k hk) n (hn n h₁) _ he hu
  · intro D hD
    obtain ⟨E,hE,he⟩ := hT D hD
    refine ⟨E,hE,?_⟩
    intro n h₁ m h₂ k hk
    obtain ⟨hs,hu⟩ := hx n h₁ k hk
    obtain ⟨ht,hv⟩ := hx m h₂ k hk
    exact he k hk (hG k hk) n m (hn n h₁) (hn m h₂) _ _ hs ht hu hv

#print axioms representation_of_free
#print axioms family_budgets
#print axioms compressed_family
#print axioms family_synthesis_transfer

end Helmholtz.Optimality.AngularParity.Disk.Wide
end
