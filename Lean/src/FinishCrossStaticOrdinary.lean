import FinishCrossStaticDilation

/-! main.tex 809–830, class C.
Ordinary single-parameter symbol estimates [Z, Chapters 4, 8, 14].
All derivatives in the inputs below are taken in the original coordinates
of the Euclidean calculus. Neither a physical h nor a h-dependent family
nor a gain on derivatives appears in the inputs. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean

variable {Q : Quantizer} {n N : ℕ} {h c C B : ℝ} {S T : Set Pair}
    {a : Symbol} {m : Plane → ℝ} {X J : Op}

/-- The quantizer is freely extended linearly off its domain, as in
Fixed.PolynomialRule. No estimates on the extension are requested. -/
def Linear (Q : Quantizer) :=
  ∀ ε > 0, ∃ A : Symbol →ₗ[ℝ] Op, ∀ a, Q ε a = A a

structure Seminorm (j : ℕ) (B : ℝ) (a : Symbol) : Prop where
  smooth : ContDiff ℝ ∞ a
  jets : ∀ i ≤ j, ∀ z, ‖iteratedFDeriv ℝ i a z‖ ≤ B

/-- Finite Taylor polynomials. The support of each coefficient is
tested on open zero sets. No uniform truncation over all orders. -/
def Expansion (Q : Quantizer) (ε : ℝ) (n N : ℕ) (D : ℝ)
    (S : Set Pair) (X : Op) :=
  ∃ u : ℕ → Symbol,
    (∀ i < n, Seminorm N D (u i) ∧ ∀ z ∉ S, u i z = 0) ∧
    ‖X - ∑ i ∈ Finset.range n, ε^i • Q ε (u i)‖ ≤ D*ε^n

structure Products (Q : Quantizer) : Prop where
  linear : Linear Q
  cv : ∃ j : ℕ, ∃ D > (0:ℝ), ∀ ε, InRange ε → ∀ B ≥ (0:ℝ),
    ∀ a, Seminorm j B a → ‖Q ε a‖ ≤ D*B
  adjoint : ∀ n N, ∃ j, ∀ B > (0:ℝ), ∃ D > (0:ℝ), ∀ ε, InRange ε →
    ∀ a, Seminorm j B a → Expansion Q ε n N D (tsupport a) ((Q ε a)†)
  product : ∀ n N, ∃ j, ∀ B > (0:ℝ), ∃ D > (0:ℝ), ∀ ε, InRange ε →
    ∀ a b, Seminorm j B a → Seminorm j B b →
      Expansion Q ε n N D (tsupport a ∩ tsupport b) (Q ε a * Q ε b)

def Positive (Q : Quantizer) :=
  ∃ j : ℕ, ∃ D > (0:ℝ), ∀ ε, InRange ε → ∀ a : Pair → ℝ,
    ContDiff ℝ ∞ a → HasCompactSupport a → FixedJets j 1 a →
      (∀ z, 0 ≤ a z) → ∀ u, -(D*ε*‖u‖^2) ≤ form (Q ε (realSymbol a)) u

structure Coefficient (c C B : ℝ) (N : ℕ) (m : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  values : ∀ x, c ≤ m x ∧ m x ≤ C
  jets : ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x, ‖iteratedFDeriv ℝ j m x‖ ≤ B

/-- Chapter 14, finite order smooth functional calculus of the
self-adjoint elliptic resolvent. The profile in the spectral variable
is fixed before all constants. -/
def Spectral (Q : Quantizer) :=
  ∀ (f : 𝓢(ℝ,ℂ)) (n N : ℕ), ∃ j, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
    ∃ D > (0:ℝ), ∀ ε, InRange ε → ∀ m, Coefficient c C B j m →
      ∀ J, IsResolvent m ε J → IsSelfAdjoint J →
      Expansion Q ε n N D (spectralRegion m f) (smooth J f)

theorem polynomial_rule (p : Linear Q) : PolynomialRule (pull Q) := by
  intro h hh n u
  obtain ⟨A,hA⟩ := p _ (step_pos hh)
  have inj : ∀ {X Y : Op}, transport hh X = transport hh Y → X = Y := fun {_ _} h => (transport hh).injective h
  apply inj
  rw [transport_pull,map_sum]
  simp only [transport_smul,transport_pull,hA]
  have he : (fun z => ∑ i ∈ Finset.range n, gap h^i • u i z) ∘ scalePhase h =
      ∑ i ∈ Finset.range n, gap h^i • (u i ∘ scalePhase h) := by
    funext z
    simp [Finset.sum_apply]
  rw [he,map_sum]
  simp only [map_smul]

theorem seminorm (v : Tested h N B S a) : Seminorm N B (a ∘ scalePhase h) :=
  ⟨v.smooth.comp (scalePhase h).contDiff,v.jets⟩

theorem localized (v : Tested h N B S a) (hs : IsClosed S) :
    tsupport (a ∘ scalePhase h) ⊆ scalePhase h ⁻¹' S :=
  closure_minimal (fun _ hz => v.support hz) (hs.preimage (scalePhase h).continuous)

theorem tested (hh : 0 < h) (p : Seminorm N B a)
    (e : ∀ z ∉ T, a z = 0) (d : T ⊆ scalePhase h ⁻¹' S) :
    Tested h N B S (a ∘ back h) := by
  refine ⟨p.smooth.comp (back h).contDiff,?_,?_⟩
  · intro z hz
    have h₁ : back h z ∈ T := by
      by_contra hn
      exact hz (e _ hn)
    have h₂ : scalePhase h (back h z) ∈ S := d h₁
    rwa [scale_back hh] at h₂
  have he : (a ∘ back h) ∘ scalePhase h = a := by
    funext z
    simp only [Function.comp_apply,back_scale hh]
  rw [he]
  exact p.jets

theorem transfer (p : Linear Q) (r : InRange h) (hB : 0 < B) (hs : IsClosed S)
    (d : T ⊆ scalePhase h ⁻¹' S)
    (e : Expansion Q (gap h) n N B T (transport r.1 X)) :
    Approx (pull Q) h n N ((n:ℝ)*B+B) S X := by
  obtain ⟨u,hu,hr⟩ := e
  let v := fun i => u i ∘ back h
  have hv : ∀ i < n, Tested h N B S (v i) :=
    fun i hi => tested r.1 (hu i hi).1 (hu i hi).2 d
  have he : ∀ i, (v i ∘ scalePhase h) = u i := by
    intro i
    funext z
    simp only [v,Function.comp_apply,back_scale r.1]
  refine ⟨hs,polynomial h n v,(tested_polynomial r hv).weaken le_rfl
    (le_add_of_nonneg_right hB.le),?_⟩
  unfold polynomial
  rw [polynomial_rule p h r.1,← StarAlgEquiv.norm_map (transport r.1),
    map_sub,map_sum]
  simp only [transport_smul,transport_pull,he]
  exact hr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
    (r.step n).1)

theorem products (p : Products Q) : Composition (pull Q) := by
  refine ⟨polynomial_rule p.linear,?_,?_,?_⟩
  · obtain ⟨j,D,hD,hv⟩ := p.cv
    refine ⟨j,D,hD,?_⟩
    intro h r a S B hB ha
    rw [← StarAlgEquiv.norm_map (transport r.1),transport_pull]
    exact hv _ (step_range r) B hB _ (seminorm ha)
  · intro n N
    obtain ⟨j,hj⟩ := p.adjoint n N
    refine ⟨j,?_⟩
    intro B hB
    obtain ⟨D,hD,hv⟩ := hj B hB
    refine ⟨(n:ℝ)*D+D,by positivity,?_⟩
    intro h r a S hs ha
    apply transfer p.linear r hD hs (localized ha hs)
    rw [transport_adjoint,transport_pull]
    exact hv _ (step_range r) _ (seminorm ha)
  intro n N
  obtain ⟨j,hj⟩ := p.product n N
  refine ⟨j,?_⟩
  intro B hB
  obtain ⟨D,hD,hv⟩ := hj B hB
  refine ⟨(n:ℝ)*D+D,by positivity,?_⟩
  intro h r a b S T hs ht ha hb
  apply transfer p.linear r hD (hs.inter ht) (inter_subset_inter
    (localized ha hs) (localized hb ht))
  rw [map_mul,transport_pull,transport_pull]
  exact hv _ (step_range r) _ _ (seminorm ha) (seminorm hb)

theorem lower (p : Positive Q) : Lower (pull Q) := by
  obtain ⟨j,D,hD,hv⟩ := p
  refine ⟨j,D,hD,?_⟩
  intro h r a ha hn u
  rw [← transport_form r.1,transport_pull]
  have he := hv _ (step_range r) (a ∘ scalePhase h)
    (ha.1.comp (scalePhase h).contDiff) (compact_scale r.1 ha.2.1) ha.2.2
    (fun z => hn _) (P1S4Local.unit 0 (unit_pos r.1) u)
  rw [LinearIsometryEquiv.norm_map] at he
  exact he

abbrev zoom (h : ℝ) (m : Plane → ℝ) := P1S4Local.zoom m 0 (unit h)

theorem coefficient (p : MetricAt h c C B N m) : Coefficient c C B N (zoom h m) := by
  have hs : ContDiff ℝ ∞ (fun x : Plane => (0:Plane) + unit h • x) :=
    contDiff_const.add (contDiff_id.const_smul _)
  exact ⟨p.smooth.comp hs,fun x => p.values _,p.jets⟩

theorem reciprocal_scale (h : ℝ) (m : Plane → ℝ) :
    reciprocal (zoom h m) = reciprocal m ∘ scalePhase h := by
  funext z
  simp only [reciprocal,zoom,P1S4Local.zoom,Function.comp_apply,scalePhase_apply,zero_add]

theorem region_closed (p : MetricAt h c C B N m) (hc : 0 < c) (f : 𝓢(ℝ,ℂ)) :
    IsClosed (spectralRegion m f) := by
  have h₁ : Continuous (fun z : Pair => m z.1) := p.smooth.continuous.comp continuous_fst
  have h₂ : Continuous (reciprocal m) := h₁.div (h₁.add (continuous_snd.norm.pow 2))
    (fun z => (add_pos_of_pos_of_nonneg (hc.trans_le (p.values z.1).1)
      (sq_nonneg _)).ne')
  exact (isClosed_tsupport _).preimage h₂

theorem resolve (hh : 0 < h) (p : MetricAt h c C B N m) (hc : 0 < c) (hC : 0 < C)
    (hJ : IsResolvent m h J) :
    IsResolvent (zoom h m) (gap h) (transport hh J) ∧ IsSelfAdjoint (transport hh J) := by
  have H₁ := (p.realized hc hC).1
  have he : J = P1S4Resolvent.resolvent m h := by
    ext f : 1
    exact ((H₁ _ _).mp ((hJ f _).mpr rfl)).symm
  obtain ⟨L⟩ := exists_model (gap h) hc hC (coefficient p).smooth.continuous
    (coefficient p).values
  have hr : IsResolvent (zoom h m) (gap h) (P1S4Resolvent.resolvent (zoom h m) (gap h)) := by
    rw [L.realizes]
    exact L.graph_iff
  have e : transport hh J = P1S4Resolvent.resolvent (zoom h m) (gap h) := by
    rw [he]
    have h₁ : IsResolvent m (gap h * unit h) (P1S4Resolvent.resolvent m (gap h * unit h)) := by
      rw [step_length hh]
      exact H₁
    have h₂ := P1S4Local.unit_resolvent 0 (unit_pos hh) h₁ hr
    rw [step_length hh] at h₂
    exact h₂
  rw [e]
  refine ⟨hr,?_⟩
  rw [L.realizes]
  exact (star_eq_adjoint _).trans L.self_J

theorem transport_cfc (hh : 0 < h) (f : 𝓢(ℝ,ℂ))
    (hJ : IsSelfAdjoint J) (ht : IsSelfAdjoint (transport hh J)) :
    transport hh (smooth J f) = smooth (transport hh J) f := by
  have hd : Continuous (fun z : ℂ => f z.re) := f.continuous.comp Complex.continuous_re
  exact StarAlgHomClass.map_cfc (S:=ℂ) (transport hh) (fun z : ℂ => f z.re) J
    hd.continuousOn (StarAlgEquiv.isometry _).continuous hJ.isStarNormal ht.isStarNormal

theorem functional (p : Linear Q) (v : Spectral Q) : Functional (pull Q) := by
  intro f n N
  obtain ⟨j,hj⟩ := v f n N
  refine ⟨j,?_⟩
  intro c C B hc hC hB
  obtain ⟨D,hD,hv⟩ := hj c C B hc hC hB
  refine ⟨(n:ℝ)*D+D,by positivity,?_⟩
  intro h r m hm J hJ hs
  have hin : spectralRegion (zoom h m) f ⊆ scalePhase h ⁻¹' spectralRegion m f := by
    intro z hz
    change reciprocal (zoom h m) z ∈ tsupport (f : ℝ → ℂ) at hz
    rw [reciprocal_scale] at hz
    exact hz
  apply transfer p r hD (region_closed hm hc f) hin
  obtain ⟨hr,ht⟩ := resolve r.1 hm hc hC hJ
  rw [transport_cfc r.1 f hs ht]
  exact hv _ (step_range r) _ (coefficient hm) _ hr ht

#print axioms polynomial_rule
#print axioms seminorm
#print axioms localized
#print axioms tested
#print axioms transfer
#print axioms products
#print axioms lower
#print axioms coefficient
#print axioms reciprocal_scale
#print axioms region_closed
#print axioms resolve
#print axioms transport_cfc
#print axioms functional
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean
end
