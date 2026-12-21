import CoBothMedia

/- Lemma 4.5 inclusive of fieldsmooth (1040–1069).
There is no hypothesis estimating either angular row in this
statement. The remaining analytic inputs from earlier sections
are displayed explicitly. 4.2 is used both on a separated pair and
off the energy support. 4.4 is used before its short time integral. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.Virial

open scoped ContDiff

variable {α : Type*} {n m : α → Medium} {h k : α → ℝ}
    {u : Medium → ℝ → Total} {w : Medium → ℝ → RowFamily}
    {R : Medium → ℝ → Resolvent} {V : Medium → ℝ → Synthesis} {G : Set Medium}
    {a b k₀ r L C Q D A P : ℝ}
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {F : ι → ℝ → Phase → Phase}
    {χ «ω» : ℝ → ℝ} {«λ₀» : Spatial} {d e E L₀ T τ B : ℝ} {κ : Kernel}
    {U : α → Evol} {S : α → Kernel}

theorem both_from_kernels
    (ha : 0 < a) (hb : 0 ≤ b) (hk₀ : 0 < k₀) (hL : r ≤ L-1)
    (hh : ∀ q, 0 < h q) (hl : ∀ q, a ≤ h q*k q) (hu : ∀ q, h q*k q ≤ b)
    (hc : 0 ≤ C) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hdata : ∀ j ∈ G, Continuous j ∧ flatOutside j r ∧ (∀ x, |j x| ≤ D))
    (hreal : ∀ j ∈ G, ∀ l : ℝ, k₀ ≤ l →
      totalSolution j l (u j l) ∧ (∀ x, anglesOf (u j l) (w j l) x) ∧
      cutResolvent (R j l) j l r (L+1) ∧
      (∀ g, agreesOn (synthesisValue (u j l) g) (V j l g) r))
    (hR : ResolventBound G R k₀ C) (hV : SynthesisBound G V k₀ C)
    (hn : ∀ q, n q ∈ G) (hm : ∀ q, m q ∈ G)
    (hprior : ∀ q, sourcePrior (n q) (m q) (h q) Q)
    (hi : flatInterior L A) (he : scaledEmbedding L P)
    (partition : smoothCover)
    (hd : 0 < d) (he₀ : 0 < e) (hτ : 0 < τ) (ht : 0 ≤ T) (hB : 0 ≤ B)
    (hmD : ∀ q y, d ≤ m q y ∧ m q y ≤ D)
    (hcutoffc : ContDiff ℝ ∞ «λ₀») (hx : spatialOne «λ₀» (L-1))
    (hcutoff : tsupport «λ₀» ⊆ closedBall (0:Plane) L₀)
    (hF : Continuous (fun v : ι × ℝ × Phase => F v.1 v.2.1 v.2.2))
    (hz : ∀ i z, F i 0 z = z) (hadd : ∀ i z s t, F i (s+t) z = F i s (F i t z))
    (hesc : ∀ i z, 0 < ‖z.2‖ → escapesFuture (F i) z)
    (hχ : ∀ u ∈ Icc (a^2) (b^2), χ u = 1)
    (hω : ∀ t : ℝ, T ≤ |t| → «ω» t = 0)
    (hωb : ∀ t ∈ Icc (-T) T, |«ω» t| ≤ B)
    (hraw : ∀ (q : α) y z, gram (weighted (m q) (w (m q) (k q)) y) (weighted (m q) (w (m q) (k q)) z) =
      ((4*Real.pi*(h q)^2:ℝ):ℂ)*S q y z)
    (hξ : ∀ p, compactSymbol p → ∀ (q : Placed α L) y,
      Integrable (fun ξ : Plane => phaseFactor (h q.1) (q.2.1) y ξ * (p (q.2.1,ξ):ℂ)))
    (hrow : ∀ p, compactSymbol p → ∀ q : Placed α L,
      Integrable (rightRow (h q.1) κ p (weighted (m q.1) (w (m q.1) (k q.1))) (q.2.1)))
    (hint : ∀ A, admissible A → ∀ q : Placed α L, IntervalIntegrable
      (fun t => timeWeight (h q.1) ((h q.1*k q.1)^2) «ω» t *
        localized (h q.1) κ A (U q.1) t (q.2.1) (q.2.1)) volume (-T) T)
    (hadj : ∀ A, admissible A → ∀ (q : Placed α L) t, localized (h q.1) κ A (U q.1) (-t) (q.2.1) (q.2.1) =
      conj (localized (h q.1) κ A (U q.1) t (q.2.1) (q.2.1)))
    (time43 : ∀ A, admissible A → asymptotic (fun q : Placed α L => h q.1) (fun C q =>
      spectralTime C (h q.1) ((h q.1*k q.1)^2) χ «ω» (twoSides (h q.1) κ A (q.2.1) (S q.1))
        (localized (h q.1) κ A (U q.1)) (q.2.1)))
    (prop42 : ∀ p, compactSymbol p → enlargedGap F τ T p → asymptotic (fun q : Placed α L => h q.1) (fun C q =>
      longDecay C (h q.1) τ T (localized (h q.1) κ (spatialPatch p) (U q.1)) (q.2.1)))
    (off42 : ∀ A, admissible A → complementAway d D e E (full A) →
      asymptotic (fun q : Placed α L => h q.1) (fun C q =>
        longDecay C (h q.1) 0 T (localized (h q.1) κ A (U q.1)) (q.2.1)))
    (rapid44 : ∀ p, compactSymbol p →
      tsupport p ⊆ phaseRegion (L₀+1) (Real.sqrt (e*d)/2) (Real.sqrt (E*D)+1) →
      coneSupport p → asymptotic (fun q : Placed α L => h q.1) (fun C q =>
      shortPair C (h q.1) τ (localized (h q.1) κ (spatialPatch p) (U q.1)) (q.2.1))) :
    ∃ C₀ δ : ℝ, 0 < C₀ ∧ 0 < δ ∧ ∀ q, h q ≤ δ →
      (∀ x, ‖x‖ ≤ L-1 → angleMass (u (m q) (k q)) x ≤ C₀ ∧
        angleMass (u (n q) (k q)) x ≤ C₀) ∧
      ∀ g : CircleL2,
        (∃ f : Space, (∀ᵐ x : Plane, f x =
           sourceWave (n q) (m q) (u (m q) (k q)) g x) ∧
          ‖f‖ ≤ C₀*(h q)^(2+mu)*‖g‖) ∧
        scaledH2 L (h q) (differenceWave (u (n q) (k q)) (u (m q) (k q)) g)
          (C₀*(h q)^(1+mu)*‖g‖) := by
  apply transfer_rows (w:=w) ha hb hk₀ hL hh hl hu hc hQ hD hA hP hdata hreal hR hV
    hn hm hprior hi he
  exact smooth_from_flow (α:=Placed α L) (h:=fun q => h q.1) (k:=fun q => k q.1)
    (m:=fun q => m q.1) (r:=fun q => w (m q.1) (k q.1)) (x:=fun q => q.2.1)
    (S:=fun q => S q.1) (U:=fun q => U q.1) (κ:=κ)
    partition hd he₀ hτ ht hB ha (fun q => hh q.1) (fun q => hl q.1)
    (fun q => hu q.1) (fun q => hmD q.1) hcutoffc (fun q => hx _ q.2.2) hcutoff hF hz hadd hesc
    hχ hω hωb (fun q => hraw q.1) hξ hrow hint hadj time43 prop42 off42 rapid44

/-- All positive real h in a continuous band, including both endpoints in k. -/
abbrev sample (G : Set Medium) (a b H : ℝ) :=
  {q : Medium × ℝ × ℝ // q.1 ∈ G ∧ 0 < q.2.1 ∧ q.2.1 ≤ H ∧
     a ≤ q.2.1*q.2.2 ∧ q.2.1*q.2.2 ≤ b}

theorem sample_nonempty {H : ℝ} (hg : G.Nonempty) (hH : 0 < H) (hab : a ≤ b) :
    Nonempty (sample G a b H) := by
  obtain ⟨j,hj⟩ := hg
  have he : H*(a/H) = a := by field_simp
  exact ⟨⟨(j,H,a/H),hj,hH,le_rfl,he.ge,he.le.trans hab⟩⟩

theorem all_parameters {H : ℝ} (smooth : Medium → ℝ → Medium) (hH : 0 < H)
    (prior : ∃ C₀ δ : ℝ, 0 < C₀ ∧ 0 < δ ∧ ∀ q : sample G a b H, q.1.2.1 ≤ δ →
      ∀ x, ‖x‖ ≤ L-1 →
        angleMass (u (smooth q.1.1 q.1.2.1) q.1.2.2) x ≤ C₀ ∧
        angleMass (u q.1.1 q.1.2.2) x ≤ C₀) :
    ∃ C₀ δ : ℝ, 0 < C₀ ∧ 0 < δ ∧ ∀ j ∈ G, ∀ z : ℝ, 0 < z → z ≤ δ →
      ∀ l : ℝ, a ≤ z*l → z*l ≤ b → ∀ x, ‖x‖ ≤ L-1 →
        angleMass (u (smooth j z) l) x ≤ C₀ ∧ angleMass (u j l) x ≤ C₀ := by
  obtain ⟨c,δ,hc,hδ,h⟩ := prior
  refine ⟨c,min H δ,hc,lt_min hH hδ,?_⟩
  intro j hj z hz hs l hl hu
  exact h ⟨(j,z,l),hj,hz,hs.trans (min_le_left _ _),hl,hu⟩ (hs.trans (min_le_right _ _))

#print axioms both_from_kernels
#print axioms sample_nonempty
#print axioms all_parameters
end Helmholtz.Paper.SmoothRows
end
