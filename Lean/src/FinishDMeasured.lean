import NextA3WindowC11
import NextD1Kernel
import NextA2Optics
import FinishAAnalytical

/-!
Lemma 4.7 of main.tex.  The two outputs, the two regularity choices
and the two measured rows are independent.  We keep the two first
variations in their physical order and subtract the double change.
Only a C¹,¹ variation requires a retained projected term.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured
open Set Filter MeasureTheory LongChain Causal
open Elliptic (PairBand Reading rawError PriorClass MediumBound c11_coefficients prior_c11_class prior_h52_class)
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Paper.SmoothRows (smoothAt RowFamily)
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators PhysicalCuts BoundedCuts BandGains RowGains
  ClassicalFacts positive_rows circle_basis physical_perturbation sobolev_input)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Nontrapping.PhysicalPrior (Sobolev)
open Helmholtz.Concentration.Virial (Coefficient C1Close)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure near)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.HourD.Flight (ClassAt regularized)
open Helmholtz.Nontrapping.EscapeGraph (band_nonneg)

section Estimate
variable {D : Operators} {H : Radial.Profile} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {G G' : Set Arc.Coeff} {χ «ω» ϑ : ℝ → ℝ}
  {a b h S K k₀ C d P A B I ε τ R U L T δ : ℝ}
  {u : Shape} {F : FilterChoice (turn*ε)} {Ω : Set Plane}
  {e : ℕ → CircleL2} {v : Signal}

/-- The larger of the costs for the two possible linear variations. -/
def changeCost (I K b C R : ℝ) : ℝ :=
  max (smoothCost C) (replCost I K b C (3*R))

def jointCost (I K b C R : ℝ) : ℝ :=
  2*changeCost I K b C R + (2*π)⁻¹*C*C

def cost (P a b B I K C R τ A : ℝ) (Ω : Set Plane) : ℝ :=
  measuredCost P a b B (jointCost I K b C R) + 2*projectionCost τ A a b Ω

theorem sum_changes {s t r w : RowFamily} {X Y : TwoAngles}
    (he : circleBasis e) (hh : 0 < h) (hu : h ≤ 1) (hc : 0 ≤ C)
    (hr : RowGains h 2 C r s) (hw : RowGains h 2 C w t) (hv : realTest v)
    (h₁ : ‖orderedInteraction false (diskRow 2 s - diskRow 2 r) (diskRow 2 t) v - X‖ ≤
      changeCost I K b C R*h^(3/2:ℝ)*qNorm v)
    (h₂ : ‖orderedInteraction true (diskRow 2 t - diskRow 2 w) (diskRow 2 s) v - Y‖ ≤
      changeCost I K b C R*h^(3/2:ℝ)*qNorm v) :
    ‖interaction s t v - X - Y - interaction r w v‖ ≤
      jointCost I K b C R*h^(3/2:ℝ)*qNorm v := by
  have hd := double_change he hh hu hc hc hr.original.1 hr.smooth.1 hr.deltaColumn hw.deltaRow v
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (qMass_norm v hv.1) (by positivity))
  let U₁ := orderedInteraction false (diskRow 2 s - diskRow 2 r) (diskRow 2 t) v
  let U₂ := orderedInteraction true (diskRow 2 t - diskRow 2 w) (diskRow 2 s) v
  let Z := interaction (diskRow 2 s-diskRow 2 r) (diskRow 2 t-diskRow 2 w) v
  have ha : interaction s t v - interaction r w v = U₁ + U₂ - Z := by
    have hsup := hv.disk (by norm_num : (5:ℝ)/4 ≤ 2)
    rw [disk_interaction hsup s t,disk_interaction hsup r w]
    exact interaction_double hr.smooth hr.original hw.smooth.1 hw.original.1 v
  rw [show interaction s t v - X - Y - interaction r w v =
    (U₁-X)+(U₂-Y)-Z from by rw [sub_eq_iff_eq_add.mp ha]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add h₁ h₂) hd').trans_eq (by unfold jointCost; ring)

/- The coefficient assumption is checked only on the changing row.
In the Sobolev case the retained angular vector is identically zero. -/
set_option maxHeartbeats 1600000 in
theorem one_change {n n' : Medium} {rev : Bool} {M : Signal →L[ℂ] BandData a b}
    (he : circleBasis e) (c : ClassicalFacts H) (hd : 0 < d) (hS : 2 < S)
    (hp : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ K)
    (hel : ∀ p ∈ G, Eligible d p) (hn : n.n ∈ G)
    (hm : smoothAt μ n.n h ∈ G) (hm' : smoothAt μ n'.n h ∈ G)
    (hε : 0 < ε) (hh : 0 < h) (hu : h ≤ 1) (hA : 0 ≤ A)
    (hF : u.Compatible (turn*ε) F) (ha : 0 < a) (hab : a ≤ b)
    (hΩ : IsCompact Ω) (hk : k₀ ≤ a/h) (hc : 1 ≤ C) (hC : K*b ≤ C)
    (hr : BandGains D n.n (smoothAt μ n.n h) a b h 2 C)
    (hr' : BandGains D n'.n (smoothAt μ n'.n h) a b h 2 C)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hs : radius h ≤ 1/2)
    (hfc : F.cost U ≤ C) (hraw : rawCost U ≤ A) (ht : (turn*ε)^(-1/4:ℝ) ≤ C)
    (hI : 0 ≤ I) (hi : SplitCost I) (hR : 0 ≤ R) (hx : ∀ x, |n.n x| ≤ L)
    (hn₀ : Sobolev (5/2) R n ∨ Coefficient n.n U)
    (hχ : Continuous χ)
    (harm : Coefficient n.n U → Nonempty (Arm D μ u F rev n.n n'.n τ h A C Ω χ M))
    (hv : realTest v) :
    let s := D.r (smoothAt μ n.n h)
    let t := D.r (smoothAt μ n'.n h)
    ∃ (Y : BandData a b) (X : ℝ → TwoAngles),
      (∀ᵐ E ∂bandMeasure a b, Y E = (χ E:ℂ) • X E) ∧
      ‖projectBand h M Y‖ ≤ projectionCost τ A a b Ω*h^(1/2:ℝ)*qNorm v ∧
      ∀ E ∈ Icc (a^2) (b^2),
        let k := Real.sqrt E/h
        ‖orderedInteraction rev (diskRow 2 (s k) - diskRow 2 (D.r n.n k))
          (diskRow 2 (t k)) v - X E‖ ≤ changeCost I K b C R*h^(3/2:ℝ)*qNorm v := by
  have hv' := qMass_norm v hv.1
  have hq := (norm_nonneg _).trans hv'
  have hc' := zero_le_one.trans hc
  rcases hn₀ with hsob | hcoeff
  · have ht' := physical_perturbation hμ hR hh hsob hx
    refine ⟨0,fun _ => 0,?_,?_,?_⟩
    · filter_upwards [Lp.coeFn_zero TwoAngles 2 (bandMeasure a b)] with E hE
      rw [hE,Pi.zero_apply,smul_zero]
    · rw [map_zero,norm_zero]
      exact mul_nonneg (mul_nonneg (projectionCost_nn τ hA a b Ω) (by positivity)) hq
    intro E hE
    have hf := wave_range ha hh hab hE
    have hk' := (div_pos ha hh).trans_le hf.1
    have hkb : h*(Real.sqrt E/h) ≤ b := by
      rw [mul_comm]
      exact (le_div_iff₀ hh).mp hf.2
    have hg := sobolev_input hp hb hel hn hm hk' (hk.trans hf.1)
      (by norm_num : (3:ℝ)/2 ≤ 2) hS ht' (hr _ hf)
    have hg' := hr' _ hf
    simp only [sub_zero]
    exact (one_replacement hi hI he hh hu hk' hkb hb.nonneg hc'
      (by positivity) hg hg'.smooth hg'.newColumn hv rev).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show replCost I K b C (3*R) ≤ changeCost I K b C R from le_max_right _ _)
        (by positivity)) hq)
  obtain ⟨arm⟩ := harm hcoeff
  obtain ⟨hf,hz,htest,_⟩ := F.project_test hh (hv.disk (by norm_num)) hv.quarter hv' hc ht
  obtain ⟨hd₁,Y,hy,hproj⟩ := arm.estimate c hd hS hp hel hm hm' hε hh hu hA hF ha hab
    hΩ hχ hr hr' hμ hs hcoeff (fun x h => n.exterior x h.le) hfc hraw htest hv
  let s := D.r (smoothAt μ n.n h)
  let t := D.r (smoothAt μ n'.n h)
  let X : ℝ → TwoAngles := fun E => orderedInteraction rev
    (lowRow 2 E (smoothAt μ n.n h) (F.defect μ h n.n) (arm.W E) (s (Real.sqrt E/h)))
    (diskRow 2 (t (Real.sqrt E/h))) (F.test h v)
  refine ⟨Y,X,hy,hproj,?_⟩
  intro E hE
  have hg' := hr' _ (wave_range ha hh hab hE)
  exact (low_comparison he rev hp hb hel hn hm ha hab hh hu hk
    (by norm_num : (3:ℝ)/2 ≤ 2) hS hc' hC hq hr hd₁ arm.green hf hz hE hg'.smooth).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show smoothCost C ≤ changeCost I K b C R from le_max_left _ _) (by positivity)) hq)


set_option maxHeartbeats 2600000 in
theorem mixed {p : MediumPair} {Q W : Op}
    (c : ClassicalFacts H) (g : Reading D μ p Q W a b h P B)
    (r : PairBand D μ p G S K k₀ d a b h C)
    (he : 0 < ε) (hA : 0 ≤ A) (hF : u.Compatible (turn*ε) F) (hΩ : IsCompact Ω)
    (hc : 1 ≤ C) (hC : K*b ≤ C) (hb : 0 ≤ B) (hp : 0 ≤ P) (hs : radius h ≤ 1/2)
    (hfc : F.cost U ≤ C) (hraw : rawCost U ≤ A) (hε : (turn*ε)^(-1/4:ℝ) ≤ C)
    (hI : 0 ≤ I) (hi : SplitCost I) (hR : 0 ≤ R)
    (hx : ∀ x, |p.1.n x| ≤ L) (hy : ∀ x, |p.2.n x| ≤ L)
    (h₁ : Sobolev (5/2) R p.1 ∨ Coefficient p.1.n U)
    (h₂ : Sobolev (5/2) R p.2 ∨ Coefficient p.2.n U)
    (left : Coefficient p.1.n U →
      Nonempty (Arm D μ u F false p.1.n p.2.n τ h A C Ω g.χ g.M))
    (right : Coefficient p.2.n U →
      Nonempty (Arm D μ u F true p.2.n p.1.n τ h A C Ω g.χ g.M))
    (hv : realTest v) :
    ‖Q (W v)‖ ≤ cost P a b B I K C R τ A Ω * Real.sqrt h *
      (window (dataError (D.r p.1.n) (D.r p.2.n) v) a b h + qNorm v) := by
  obtain ⟨e,he'⟩ := circle_basis
  have hh := r.pos
  have hv' := qMass_norm v hv.1
  have hq := (norm_nonneg _).trans hv'
  have hc' := zero_le_one.trans hc
  obtain ⟨Y,X,hy₁,hy₂,hy₃⟩ :=
    one_change (n:=p.1) (n':=p.2) he' c r.low r.disk r.cuts r.bounded r.eligible r.left r.first r.second
      he hh r.small hA hF r.lo r.hi hΩ r.threshold hc hC r.rows r.rows'
      r.support hs hfc hraw hε hI hi hR hx h₁ g.hχ left hv
  obtain ⟨Y',X',hy₁',hy₂',hy₃'⟩ :=
    one_change (n:=p.2) (n':=p.1) he' c r.low r.disk r.cuts r.bounded r.eligible r.right r.second r.first
      he hh r.small hA hF r.lo r.hi hΩ r.threshold hc hC r.rows' r.rows
      r.support hs hfc hraw hε hI hi hR hy h₂ g.hχ right hv
  have hZ := g.toGramBranch.input hv
  rw [g.first,g.second] at hZ
  let Z := g.N (W v)
  have hr : ∀ᵐ E ∂bandMeasure a b, ‖(Z-Y-Y') E -
      (g.χ E:ℂ) • fieldData (D.r p.1.n) (D.r p.2.n) v (Real.sqrt E/h)‖ ≤
        B*(jointCost I K b C R*h^(3/2:ℝ)*qNorm v) := by
    have hi' : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hi',hZ,hy₁,hy₁',Lp.coeFn_sub Z Y,Lp.coeFn_sub (Z-Y) Y']
      with E hE h₀ h₁ h₂ h₃ h₄
    have hf := wave_range r.lo hh r.hi hE
    change Z E = _ at h₀
    rw [h₄,Pi.sub_apply,h₃,Pi.sub_apply,h₀,h₁,h₂,← smul_sub,← smul_sub,
      ← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (g.energy E hE) (sum_changes he' hh r.small hc'
      (r.rows _ hf) (r.rows' _ hf) hv (hy₃ E hE) (hy₃' E hE)) (norm_nonneg _) hb
  have hS : 3/2 < S := lt_trans (by norm_num) r.disk
  have hcont := field_continuous (positive_rows c r.low hS r.cuts r.left (r.eligible _ r.left))
    (positive_rows c r.low hS r.cuts r.right (r.eligible _ r.right)) hv
  have hcost : 0 ≤ changeCost I K b C R :=
    (show 0 ≤ smoothCost C by unfold smoothCost; positivity).trans (le_max_left _ _)
  have hj : 0 ≤ jointCost I K b C R := by unfold jointCost; positivity
  have hm := measured_residual r.lo r.hi hh hb hj hq hp g.test g.hχ g.energy hcont
    (data_integrable r.lo hh hcont b) (fun k _ => le_abs_self _) hr
  have hres := restore_projection
    (W:=waveBand (dataError (D.r p.1.n) (D.r p.2.n) v) a b h) hh (projectionCost_nn τ hA a b Ω)
    (mul_nonneg (Real.sqrt_nonneg _) (band_nonneg _ _ _ _)) hm hy₂ hy₂'
  rw [waveBand_window _ _ _ hh,← Real.sqrt_eq_rpow] at hres
  rw [g.gram,project_gram]
  exact hres


#print axioms mixed
end Estimate

/- The terminal points of the first and third legs may be different.
Both are in the same ball about z.  The ray gap is computed before
choosing either of the output symbols. -/
section PairRays
open Early
open Helmholtz.P1Path hiding Phase
open Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving Helmholtz.P1S4Profile Helmholtz.P1S4RawProp
open Helmholtz.Concentration.Shortening.Rounding (Fn)
open Helmholtz.WFA3 (expand_term)
open Helmholtz.P1S4Integral (term)
variable {m n : ℝ → Plane → ℝ} {χ ϑ : ℝ → ℝ} {B B' E J K F : Symbol}
    {Z : Set Phase} {z : Phase} {r h T ε : ℝ} {w : Fn}

section Cover
variable (D : RayCover m χ E B r) (L : RayCover m ϑ J K r) (N : RayCover n χ F B' r)
def separate (hz : z ∈ Z) (hb : near B z r) (hb' : near B' z r) (i : N.Index × D.Index × L.Index) :
    Triplet m n Z r :=
  ⟨z,hz,D.box i.2.1,L.box i.2.2,N.box i.1,hb _ (D.active i.2.1),hb' _ (N.active i.1)⟩

theorem expanded_separate (hm : Smoothing m) (hn : Smoothing n)
    (hz : z ∈ Z) (hb : near B z r) (hb' : near B' z r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (x : Plane) (t : Times) (q v : Plane → ℂ),
      Test q → Test v →
      term (side (physical m E B χ) h (-(t 0)) x) (side (physical n F B' χ) h (-(t 2)) x)
        (hub (physical m J K ϑ) h (t 1)) q v =
        ∑ i, (separate D L N hz hb hb' i).term h x t 1 q v := by
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr fun i => (D.box i).joint hm,
    eventually_all.mpr fun j => (L.box j).joint hm,
    eventually_all.mpr fun k => (N.box k).joint hn] with h hh hd hl hn x t q v hq hv
  have hp : 0 < h := hh
  rw [D.side_eq hp,N.side_eq hp,L.hub_eq hp,← one_mul (term _ _ _ _ _)]
  exact expand_term (L := fun i => side (D.box i).W h (-(t 0)) x)
    (K := fun j => hub (L.box j).W h (t 1))
    (N := fun k => side (N.box k).W h (-(t 2)) x)
    (fun i => (hd i).side_cont continuous_const continuous_const continuous_id)
    (fun j => (hl j).hub_cont continuous_const continuous_fst continuous_snd)
    (fun k => (hn k).side_cont continuous_const continuous_const continuous_id) hq hv 1

end Cover

theorem paired_instant (hc : Calculus) (H : ChainReady w Z T r) (hT : 0 ≤ T)
    (M : Motion m) (N : Motion n)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w r ∧ C1Close (n h) w r)
    (u : Shape) (he : 0 < ε) (hε : 8*π*ε < r)
    (D : RayCover m χ E B r) (L : RayCover m ϑ J K r) (R : RayCover n χ F B' r)
    (hz : z ∈ Z) (hb : near B z r) (hb' : near B' z r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ q v : Signal,
      Test (first m u.θ u.β ε h q) ∧ Test (divided m n u.θ u.β ε h v) ∧
      Instant T h C (rayOuter m χ E B h) (rayCenter m ϑ J K h) (rayOuter n χ F B' h)
        (first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v) ‖q‖ ‖v‖ := by
  let ι := R.Index × D.Index × L.Index
  let P : ι → Triplet m n Z r := separate D L R hz hb hb'
  obtain ⟨C,hC,hbound⟩ := instant_triplet hc H hT M N hclose u he hε P
  refine ⟨(Fintype.card ι:ℝ)*C,by positivity,?_⟩
  filter_upwards [hbound,expanded_separate D L R M.smooth N.smooth hz hb hb',
    first_test M.smooth u.θ u.β u.θcompact he,
    divided_test M.smooth N.smooth u.θ u.β u.θcompact he] with h hbound hsum hq hv q v
  refine ⟨hq q,hv v,?_⟩
  intro x t ht s hs y hy
  let τ : Times := ![t,s,y]
  have ht' : ∀ i, |τ i| ≤ T := by
    intro i
    fin_cases i
    · exact abs_le.mpr ht
    · exact abs_le.mpr hs.2
    · exact abs_le.mpr hy
  have hp : 0 ≤ τ 1 := (show 0 < s from hs.1).le
  change ‖term (side (physical m E B χ) h (-(τ 0)) x) (side (physical n F B' χ) h (-(τ 2)) x)
    (hub (physical m J K ϑ) h (τ 1)) _ _‖ ≤ _
  rw [hsum x τ _ _ (hq q) (hv v)]
  refine (norm_sum_le _ _).trans ?_
  have hpoint (i : ι) := hbound i x τ ht' hp q v
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at htotal
  exact htotal.trans_eq (by ring)

theorem paired_uniform (hc : Calculus) (H : ChainReady w Z T r) (hT : 0 ≤ T)
    (M : Motion m) (N : Motion n)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w r ∧ C1Close (n h) w r)
    (u : Shape) (he : 0 < ε) (hε : 8*π*ε < r) (hχ : Profile χ) (hϑ : Profile ϑ)
    (hB : Pure B) (hB' : Pure B') (hE : Pure E) (hJ : Pure J) (hK : Pure K) (hF : Pure F)
    (hz : z ∈ Z) (hb : near B z r) (hb' : near B' z r) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A ≥ P, ∀ q v : Signal, ‖q‖ ≤ A →
      realTest v → ThreeBounds T h A (qNorm v)
        (fun t x y => conj (fieldKernel m E B χ h (-t) y x))
        (fun t x y => conj (fieldKernel m J K ϑ h t y x))
        (fun t x y => conj (fieldKernel n F B' χ h (-t) y x))
        (first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v) := by
  obtain ⟨L⟩ := ray_cover m hE hB hχ H.pos
  obtain ⟨I⟩ := ray_cover m hJ hK hϑ H.pos
  obtain ⟨R⟩ := ray_cover n hF hB' hχ H.pos
  obtain ⟨C,hC,hbound⟩ := paired_instant hc H hT M N hclose u he hε L I R hz hb hb'
  obtain ⟨B₁,_,h₁⟩ := outer_cap M.smooth hE hB hχ
  obtain ⟨B₂,_,h₂⟩ := center_cap M.smooth hJ hK hϑ
  obtain ⟨B₃,_,h₃⟩ := outer_cap N.smooth hF hB' hχ
  obtain ⟨G,D,_,_,hg⟩ := P1S4Budget.both M.smooth N.smooth u.θ u.β u.θcompact u.βzero
    he zero_lt_one 0
  refine ⟨max C (max G (max B₁ (max B₂ B₃))),hC.trans (le_max_left _ _),?_⟩
  filter_upwards [self_mem_nhdsWithin,hbound,hg,h₁,h₂,h₃] with h hh H₀ H₁ h₁ h₂ h₃
  have hp : 0 < h := hh
  intro A hA q v hq hv
  simp only [max_le_iff] at hA
  obtain ⟨hac,hag,ha₁,ha₂,ha₃⟩ := hA
  have ha := hC.trans hac
  have hv' := qMass_norm v hv.1
  obtain ⟨hqt,hvt,hi⟩ := H₀ q v
  obtain ⟨hqm,hvm⟩ := H₁ 1 le_rfl A D hag le_rfl q v
  refine ⟨h₁ T A ha₁,h₂ T A ha₂,h₃ T A ha₃,hqt,hvt,?_,?_,?_⟩
  · simpa only [pow_one] using hqm.physical.trans
      (mul_le_mul_of_nonneg_left hq (by positivity))
  · simpa only [pow_one] using hvm.physical.trans
      (mul_le_mul_of_nonneg_left hv' (by positivity))
  intro x t ht s hs y hy
  exact (hi x t ht s hs y hy).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hac (by positivity)) hq
      (norm_nonneg _) (by positivity)) hv' (norm_nonneg _) (by positivity))

end PairRays

section Source
open Late (small_radius)
variable {G : Set Arc.Coeff} {T a b S K k₀ d δ W ε : ℝ}
    {ϑ «ω» : ℝ → ℝ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {Y : Radial.Profile} {U : ClassAt}
    {m : ℝ → Plane → ℝ} {p : ℝ → Medium}

theorem source_if (ref : StaticConstruction.ClassicalRules) (P : Physics Y G D S k₀ K d)
    (hs : 5 ≤ S) (ha : 0 < a) (hb : a ≤ b) (hϑ : Profile ϑ) (hd : 0 < δ)
    (hone : ∀ E ∈ Icc (a^2) (b^2), ∀ s, |s-E| < δ → ϑ s = 1)
    (hω : Clock «ω» T) (X : Exit m ϑ «ω» S T) (M : MediumAt G U m d)
    (F : FilterChoice (turn*ε)) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (W : ℝ)
    (hm : ∀ h, m h = smoothAt μ (p h).n h) :
    ∃ (J : Symbol) (C₀ : ℝ), Pure J ∧ 0 ≤ C₀ ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ C₀, Coefficient (p h).n W →
        SourceWindow D μ F (p h).n a b h C «ω» (fieldKernel m J J ϑ h) := by
  classical
  let q := fun h => if Coefficient (p h).n W then F.defect μ h (p h).n else (0 : Plane → ℝ)
  have hq : ∀ᶠ h in 𝓝[>] (0:ℝ), Continuous (q h) := by
    filter_upwards [self_mem_nhdsWithin,small_radius,M.admitted] with h hh ht hg
    have hc : Continuous (smoothAt μ (p h).n h) := by
      rw [← hm h]
      exact hg.1.1.continuous
    by_cases hcoeff : Coefficient (p h).n W
    · rw [show q h = F.defect μ h (p h).n by simp only [q,if_pos hcoeff]]
      exact (filtered_defect F hμ hh ht.1 ht.2 hcoeff
        (fun x hx => (p h).exterior x hx.le) hc le_rfl le_rfl).2.1
    · rw [show q h = 0 by simp only [q,if_neg hcoeff]]
      exact continuous_const
  obtain ⟨J,C₀,hJ,hC,h⟩ :=
    source_window ref P hs ha hb hϑ hd hone hω X M.motion M.admitted hq
  refine ⟨J,C₀,hJ,hC,?_⟩
  filter_upwards [h] with t ht C hc hcoeff
  obtain ⟨V,hv,hv',hue⟩ := ht C hc
  rw [hm t,show q t = F.defect μ t (p t).n by simp only [q,if_pos hcoeff]] at hv
  exact ⟨V,hv,hv',hue⟩

end Source

section PairedArms
open Late (clock_bound clock_support)
open Helmholtz.P1S4Budget (first divided)
variable {a b h T A C S ε : ℝ} {χ ϑ «ω» : ℝ → ℝ} {m n : ℝ → Plane → ℝ}
    {v w : Plane → ℝ} {u : Shape} {F : FilterChoice (turn*ε)}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {D : Operators} {B B' E J K L : Symbol}
    {rev : Bool} {s t : ResolvingRows} {M : Signal →L[ℂ] BandData a b}

def PairedLegs (m n : ℝ → Plane → ℝ) (u : Shape) (ε T : ℝ) (χ ϑ : ℝ → ℝ)
    (B B' E J K L : Symbol) (h A : ℝ) : Prop :=
  ∀ q v : Signal, ‖q‖ ≤ A → realTest v →
    ThreeBounds T h A (qNorm v)
      (fun t x y => conj (fieldKernel m E B χ h (-t) y x))
      (fun t x y => conj (fieldKernel m J K ϑ h t y x))
      (fun t x y => conj (fieldKernel n L B' χ h (-t) y x))
      (first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v)

theorem make_arm (hm : m h = smoothAt μ v h) (hn : n h = smoothAt μ w h)
    (hM : measuresRows χ (orderRows rev s t) M)
    (hs : ∀ x ∉ (Metric.closedBall (0:Plane) S), ∀ E, s E x = 0)
    (hω : Clock «ω» T) (hu : ∀ t ∈ times T, |«ω» t| ≤ A)
    (h₁ : DiskDensity a b h A χ «ω» (Metric.closedBall (0:Plane) S) s (D.r (m h)) (m h) (fieldKernel m B E χ h))
    (h₂ : DiskDensity a b h A χ «ω» (Metric.closedBall (0:Plane) S) t (D.r (n h)) (n h) (fieldKernel n B' L χ h))
    (hw : SourceWindow D μ F v a b h C «ω» (fieldKernel m J K ϑ h))
    (H : PairedLegs m n u ε T χ ϑ B B' E J K L h A) :
    Nonempty (Arm D μ u F rev v w T h A C (Metric.closedBall (0:Plane) S) χ M) := by
  obtain ⟨W,hG,hW,he⟩ := hw
  have hc : Comparison rev T h A (Metric.closedBall (0:Plane) S) χ «ω» s t (D.r (m h)) (D.r (n h)) (m h) (n h)
      (fieldKernel m B E χ h) (adjKernel (fieldKernel m J K ϑ h))
      (fieldKernel n B' L χ h) W M := by
    refine ⟨hM,hs,hω.smooth.continuous,clock_support hω,hu,h₁,h₂,?_⟩
    intro r _ z y hz hy
    have inv (X : Kernel) : adjKernel (adjKernel X) = X := by
      funext t x y
      simp [adjKernel]
    rw [inv]
    exact he r y z hy hz
  rw [hm,hn] at hc
  refine ⟨⟨s,t,_,_,_,W,«ω»,hc,hW,hG,?_⟩⟩
  intro q y hq hy
  have hq' : first m u.θ u.β ε h q = first (smoothAt μ v) u.θ u.β ε h q := by
    funext x
    rw [first,first,hm]
  have hy' : divided m n u.θ u.β ε h y =
      divided (smoothAt μ v) (smoothAt μ w) u.θ u.β ε h y := by
    funext x
    simp only [divided,Helmholtz.P1S4Budget.factor,hm,hn]
  rw [← hq',← hy']
  simpa only [reverse_kernel,adjKernel] using! H q y hq hy

def PairedDirection (D : Operators) (μ : Measure Plane) (F : FilterChoice (turn*ε)) (u : Shape)
    (rev : Bool) (m n : ℝ → Plane → ℝ) (v w : Plane → ℝ) (B B' : Symbol)
    (S a b T h A C : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ (p : Weights (m h)) (q : Weights (n h)) (M : Signal →L[ℂ] BandData a b),
    measuresRows χ (orderRows rev (observed p h (D.V (m h)) S B)
      (observed q h (D.V (n h)) S B')) M →
    Nonempty (Arm D μ u F rev v w T h A C (Metric.closedBall (0:Plane) S) χ M)

theorem paired_direction (X : Early.Leg D m χ «ω» E S a b T) (Y : Early.Leg D n χ «ω» L S a b T)
    (H : Clock «ω» T) (hB : Causal.Fits S B) (hB' : Causal.Fits S B')
    {v w : ℝ → Plane → ℝ} (hm : ∀ h, m h = smoothAt μ (v h) h)
    (hn : ∀ h, n h = smoothAt μ (w h) h)
    (hL : ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A ≥ P, PairedLegs m n u ε T χ ϑ B B' E J K L h A)
    {R : ℝ} (hw : ∀ᶠ h in 𝓝[>] (0:ℝ), Coefficient (v h) R →
      SourceWindow D μ F (v h) a b h C «ω» (fieldKernel m J K ϑ h))
    (rev : Bool) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A ≥ P, Coefficient (v h) R →
      PairedDirection D μ F u rev m n (v h) (w h) B B' S a b T h A C χ := by
  obtain ⟨P,hP,hp⟩ := hL
  obtain ⟨R,hR,hr⟩ := X.density B hB
  obtain ⟨U,hU,hu⟩ := Y.density B' hB'
  obtain ⟨V,hV,hv⟩ := clock_bound H
  refine ⟨P+R+U+V,by positivity,?_⟩
  filter_upwards [hp,hr,hu,hw,self_mem_nhdsWithin] with h hl hr hu hw hh A ha hcoeff p q M hM
  have hh' : 0 < h := hh
  refine make_arm (hm h) (hn h) hM ?_ H (fun t ht => (hv t ht).trans (by linarith))
    ?_ ?_ (hw hcoeff) (hl A (by linarith))
  · intro x hx r
    apply trace_zero hB.1 hh' p
    intro hx'
    exact hx (by simpa [Metric.mem_closedBall] using
      (show ‖x‖ ≤ S by linarith [hB.2 x hx']))
  · intro r hs x hx y hy
    exact (hr p (Metric.closedBall (0:Plane) S) r hs x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro r hs x hx y hy
    exact (hu q (Metric.closedBall (0:Plane) S) r hs x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end PairedArms

section Gram
open Early
open Helmholtz.WFA3 (LocalShort)
variable {w f : Plane → ℝ} {Z : Set Phase} {ρ τ T d γ s t₀ : ℝ}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {B B' : Symbol} {z : Phase}

theorem inactive_pair (hg : 0 < γ) (f : Plane → ℝ) (d : ℝ) (B B' : Symbol) :
    ¬ Late.Active f d γ B B B' := by
  intro h
  obtain ⟨q,hq,_⟩ := h.witnesses
  have hy : q.1 ∈ footprint B := ⟨q,hq,rfl⟩
  linarith [h.rises q.1 hy q.1 hy]

theorem paired_diagonal (pair : BilinearPlancherel)
    (S : Late.Stage w f Z ρ τ T d γ s m n χ «ω» α B B' z) (inside : Late.Inside ρ B')
    (loc : LocalShort m n χ B B' t₀) (hz : shortWeight «ω» α 0 = 1)
    (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*t₀)
    {a b : ℝ} (H : TimeGap.Band χ «ω» a b T) :
    ∀ A : ℝ, 0 ≤ A → DiagonalEstimate m n B B' χ «ω» a b A := by
  intro A hA
  obtain ⟨M⟩ := S.first
  obtain ⟨N⟩ := S.second
  have hb := S.left
  have ha := S.time.smooth
  obtain ⟨J,hJ,hj⟩ := S.dropped hb S.right S.inside inside S.start S.start' 0
  obtain ⟨K,hK,hk⟩ := local_short_operator M.smooth N.smooth S.profile hb S.right hb S.right
    loc (weights_short H ha) hz (short_support H α) ht
  obtain ⟨C,hC,hc⟩ := field_cap m H hb hb
  obtain ⟨C',hC',hc'⟩ := field_cap n H S.right S.right
  obtain ⟨q,hq⟩ := H.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport H.compact.norm
  have hd (t : ℝ) (_ : t ∈ Icc (-T) T) : |«ω» t| ≤ ‖«ω» q‖ := hq t
  let X := twoLoss a b A (timeCap T ‖«ω» q‖ (C+C'))
  let L := K+(X+J)*(area (footprint B)+1)
  have hX : 0 ≤ X := two_loss_nn a b hA (time_cap_nn T (norm_nonneg _) (by positivity))
  have hvol : 0 ≤ area (footprint B) := ENNReal.toReal_nonneg
  have hL : 0 < L := by unfold L;positivity
  refine ⟨Real.sqrt L,by positivity,?_⟩
  filter_upwards [hj,hk,field_joint M hb S.profile,field_joint N S.right S.profile,
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hj hk hw hv h₀ h₁ R hR hS hW hV
  have hh : 0 < h := h₀
  have hu : h ≤ 1 := le_of_lt h₁
  obtain ⟨Q,hQ,hk'⟩ := hk
  obtain ⟨P,hP⟩ := create_measurement a b hR (footprint_compact hb)
    (fun x hx E => Or.inl (hS x hx E))
  have hp := gram_acts hh hP hP
  refine ⟨P,hP,hp,norm_factor hh hL.le hP hp ?_⟩
  let W := fieldKernel m B B χ h
  let V := fieldKernel n B' B' χ h
  have htime (x y : Plane) : ‖productKernel a b h χ R R x y -
        piece h T (wholeWeight «ω») W V x y‖ ≤ X := by
    have he := two_times pair hh hu le_rfl hA (add_nonneg hC.le hC'.le) (norm_nonneg _)
      hR hR hw hv H.smooth.continuous (stopped H) H.even hd
      (fun t _ x y => (hc h hh t x y).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC'.le) (sq_nonneg _)))
      (fun t _ x y => (hc' h hh t x y).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (sq_nonneg _))) hW hV x y
    rwa [Real.rpow_zero,mul_one] at he
  have hbound (x y : Plane) : ‖productKernel a b h χ R R x y -
        piece h T (shortWeight «ω» α) W V x y‖ ≤ X+J := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (piece h T (wholeWeight «ω») W V x y) _).trans
      (add_le_add (htime x y) ?_)
    rw [split_piece h T H.smooth.continuous ha.continuous hw hv]
    exact (hj (inactive_pair S.win.gap f d B B') x y).trans
      (mul_le_of_le_one_right hJ.le (by simpa using hu))
  have hm := (product_continuous hh hR hR a b).measurable.sub
    (piece_measurable h T (weights_short H ha).continuous hw hv)
  have hpair : supportedPair (footprint B)
      (fun x y => productKernel a b h χ R R x y - piece h T (shortWeight «ω» α) W V x y) := by
    intro x y hxy
    dsimp only
    rw [diagonal_support a b h χ hS x y hxy,
      piece_support h T _ V (field_support hb hh m χ) x y hxy,sub_self]
  have hsub := compact_schur (footprint_compact hb) (subtract_kernel hp hQ)
    hm hpair (by positivity : 0 < X+J) hbound
  calc
    ‖gramOperator h P P‖ = ‖Q+(gramOperator h P P-Q)‖ := by congr 1;abel
    _ ≤ L := (norm_add_le _ _).trans (add_le_add hk' hsub)

end Gram

section Geometry
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.Concentration.Virial (flatOutside)
variable {Z : Set Phase} {z : Phase} {χ : ℝ → ℝ} {B B' : Symbol}
  {r V s a b l u J S T ρ τ : ℝ} {w : Arc.Coeff}

/-- Enlarge the spectral profile *within* the prescribed band. -/
theorem same_band (H : Energy χ a b) :
    ∃ ψ, Energy ψ a b ∧ ∀ E ∈ tsupport χ, ψ E = 1 := by
  rcases (tsupport χ).eq_empty_or_nonempty with hempty | hnon
  · exact ⟨χ,H,by simp [hempty]⟩
  let m := (a^2+b^2)/2
  let R := (b^2-a^2)/2
  obtain ⟨x,hx,hmax⟩ := H.profile.compact.isCompact.exists_isMaxOn hnon
    (show ContinuousOn (fun t : ℝ => dist t m) (tsupport χ) by fun_prop)
  have hm : dist x m < R := by
    rw [Real.dist_eq,abs_lt]
    unfold m R
    constructor <;> linarith [(H.cover hx).1,(H.cover hx).2]
  let t := dist x m
  have ht : 0 ≤ t := dist_nonneg
  have ht' : t < R := hm
  let ψ : ContDiffBump m := ⟨(2*t+R)/3,(t+2*R)/3,by linarith,by linarith⟩
  have hsub : tsupport (ψ : ℝ → ℝ) ⊆ Ioo (a^2) (b^2) := by
    have hclose : tsupport (ψ : ℝ → ℝ) ⊆ Metric.closedBall m ((t+2*R)/3) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro E hE
      apply Metric.mem_closedBall.mpr
      exact le_of_not_gt fun h => hE (ψ.zero_of_le_dist h.le)
    intro E hE
    have h := (Metric.mem_closedBall.mp (hclose hE)).trans_lt (by linarith : (t+2*R)/3 < R)
    rw [Real.dist_eq,abs_lt] at h
    unfold m R at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨ψ,⟨H.pos,H.order,⟨ψ.contDiff,ψ.hasCompactSupport,?_⟩,hsub⟩,?_⟩
  · exact fun _ h => (sq_pos_of_pos H.pos).trans (hsub h).1
  intro E hE
  apply ψ.one_of_mem_closedBall
  exact Metric.mem_closedBall.mpr ((show dist E m ≤ t from hmax hE).trans
    (by linarith : t ≤ (2*t+R)/3))

theorem momentum_caps (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    ∃ r V : ℝ, 0 < r ∧ 0 < V ∧ ∀ z ∈ Z, ‖z.2‖ ∈ Icc r V := by
  rcases Z.eq_empty_or_nonempty with h|hne
  · exact ⟨1,1,zero_lt_one,zero_lt_one,by simp [h]⟩
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne (continuous_snd.norm.continuousOn)
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hne (continuous_snd.norm.continuousOn)
  exact ⟨‖x.2‖,‖y.2‖,norm_pos_iff.mpr (hz x hx),norm_pos_iff.mpr (hz y hy),
    fun _ h => ⟨hmin h,hmax h⟩⟩

theorem pair_cutoffs (hχ : Profile χ) (hr : 0 < r) (hV : 0 < V)
    (hz : ‖z.2‖ ∈ Icc r V) (hs : s ≤ aperture r 2)
    (hB : Pure B) (hB' : Pure B') (hb : near B z s) (hb' : near B' z s) :
    Cutoffs B B' χ (r/2) (2*V) 1 ∧ ∀ x η, B' x η ≠ 0 → ‖η‖ ≤ 2*V := by
  have close {D : Symbol} (hd : near D z s) (x ξ : Plane) (hx : D x ξ ≠ 0) :
      dist z.2 ξ ≤ aperture r 2 := by
    have h := hd (x,ξ) (subset_tsupport _ hx)
    rw [Prod.dist_eq] at h
    rw [dist_comm]
    exact (le_of_max_le_right h).trans hs
  have hang : (2:ℝ) ≤ ‖unitDir z.2 + unitDir z.2‖ := by
    rw [← two_smul ℝ,norm_smul,unit_dir (norm_pos_iff.mp (hr.trans_le hz.1)),Real.norm_eq_abs]
    norm_num
  refine ⟨⟨half_pos hr,by positivity,zero_lt_one,hB.smooth,hB'.smooth,
    hχ.smooth,hB.compact,hB'.compact,hχ.compact,?_⟩,?_⟩
  · intro x ξ η hξ hη
    have h := angular_enlargement hr (by norm_num) hz hz hang
      (close hb x ξ hξ) (close hb' x η hη)
    exact ⟨h.1.1,h.1.2,h.2.1.1,by simpa only [show (2:ℝ)/2 = 1 by norm_num] using! h.2.2⟩
  intro x η hη
  exact (angular_drift hr (by norm_num) le_rfl hz (close hb' x η hη)).1.2

theorem fit (hB : Pure B) (hb : near B z s) (hs : s ≤ 1)
    (hz : ‖z.1‖+2 ≤ S) : Causal.Fits S B := by
  refine ⟨hB,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hd := hb y hy
  rw [Prod.dist_eq,max_le_iff] at hd
  have h := dist_triangle y.1 z.1 0
  rw [dist_zero_right,dist_zero_right] at h
  change ‖y.1‖+1 ≤ S
  linarith [hd.1]

theorem shared_window {A : Set Medium} {G : Set Arc.Coeff} (H : Arc.Cohort A G l u J)
    (hw : w ∈ G) (hg : Arc.Dynamics w) (hk : IsCompact Z)
    (hr : 0 < r) (hmin : ∀ z ∈ Z, r ≤ ‖z.2‖)
    (hρ : 1 < ρ) (ht : 0 < τ) (T : ℝ) :
    ∃ (f : Arc.Coeff) (d γ s t : ℝ),
      Late.Window w f Z ρ τ T d γ s ∧ Early.ChainReady w Z T t := by
  obtain ⟨f,c,hf,_,hc,hp⟩ := Arc.potential hg.2 hρ H.lower (H.floor w hw)
  have hflat : flatOutside w ρ :=
    fun x hx => H.exterior w hw x (hρ.trans hx)
  have hu := H.lower.trans_le H.upper
  have he (z : Phase) (hz : z ∈ Z) : r^2/u ≤ sampledEnergy w z :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hr.le (hmin z hz) 2)
      (H.lower.trans_le (H.floor w hw z.1))
      ((le_abs_self _).trans ((H.first w hw).bound z.1))
  obtain ⟨d,s,hwin⟩ := Late.window hg.1 (H.first w hw).cd (H.bounds hw) hflat
    hk he (by positivity) hc hp hf.continuous ht T
  obtain ⟨t,_,ht'⟩ := Early.robust_radius hg.1 (H.first w hw).cd
    (fun x => H.lower.trans_le (H.floor w hw x)) hk
    (fun z hz => lt_of_lt_of_le (by positivity : 0 < r^2/u) (he z hz)) T
  exact ⟨f,d,_,s,t,hwin,ht'⟩

end Geometry

section Physical
variable {D : Operators} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {H : Radial.Profile} {p : MediumPair} {χ «ω» : ℝ → ℝ} {l : Plane → ℝ}
    {G : Set Arc.Coeff} {V : ClassAt} {m n : ℝ → Plane → ℝ}
    {a b h S C T K d k₀ : ℝ} {B B' : Symbol} {Q W : LongChain.Op}

/-- Real H^(1/4) data with support in the closed spatial ball. -/
def PaperTest (v : Signal) :=
  Integrable (qMass v) ∧ (∀ᵐ x : Plane, (v x).im = 0) ∧
    ∀ᵐ x : Plane, 5/4 < ‖x‖ → v x = 0

theorem PaperTest.test {v : Signal} (h : PaperTest v) : realTest v := by
  have hnull : ∀ᵐ x : Plane, x ∉ Metric.sphere (0:Plane) (5/4) := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Plane) (5/4)
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2,hnull] with x hx hn hle
  exact hx (lt_of_le_of_ne hle fun he => hn
    (Metric.mem_sphere.mpr (by rw [dist_zero_right,he])))

/-- Product of the two spectral densities, with the physical input
cutoff. The two square roots are retained in the input rows. -/
def Normal (D : Operators) (m n : Arc.Coeff) (B B' : Symbol) (χ : ℝ → ℝ)
    (l : Plane → ℝ) (S a b h : ℝ) (Q : LongChain.Op) : Prop :=
  ∃ (w : Weights m) (z : Weights n),
    kernelAction Q (productKernel a b h χ (observedPair D S h B B' w z)
      (inputRows h (fun _ _ => 1) l m n (D.r m) (D.r n)))

theorem Normal.unique {m n : Arc.Coeff} {V : LongChain.Op}
    (hq : Normal D m n B B' χ l S a b h Q)
    (hv : Normal D m n B B' χ l S a b h V) : Q = V := by
  obtain ⟨w,z,hw⟩ := hq
  obtain ⟨w',z',hv⟩ := hv
  rw [weights_unique w' w,weights_unique z' z] at hv
  exact kernel_unique hw hv

/-- Both the existence of T_B and the bound for every realization
of its kernel. The input is v / sqrt(m₁ m₂). -/
def Conclusion (D : Operators) (μ : Measure Plane) (p : MediumPair)
    (B B' : Symbol) (χ : ℝ → ℝ) (l : Plane → ℝ) (S a b h C : ℝ) : Prop :=
  let m := smoothAt μ p.1.n h
  let n := smoothAt μ p.2.n h
  (∃ Q : LongChain.Op, Normal D m n B B' χ l S a b h Q) ∧
  ∀ v : Signal, PaperTest v →
    (∃ F : Signal, contrastInput m n F v) ∧
    ∀ F : Signal, contrastInput m n F v →
      ∀ Q : LongChain.Op, Normal D m n B B' χ l S a b h Q →
        ‖Q F‖ ≤ C * Real.sqrt h *
          (Helmholtz.Nontrapping.window (dataError (D.r p.1.n) (D.r p.2.n) v) a b h + qNorm v)

theorem conclude {C₀ : ℝ}
    (hn : Normal D (smoothAt μ p.1.n h) (smoothAt μ p.2.n h) B B' χ l S a b h Q)
    (hw : ActsBy W (Arc.gramWeight (smoothAt μ p.1.n h) (smoothAt μ p.2.n h)))
    (hc : C₀ ≤ C)
    (hb : ∀ v, realTest v → ‖Q (W v)‖ ≤ C₀*Real.sqrt h*
      (Helmholtz.Nontrapping.window (rawError D p v) a b h + qNorm v)) :
    Conclusion D μ p B B' χ l S a b h C := by
  refine ⟨⟨Q,hn⟩,?_⟩
  intro v hv
  have hf : contrastInput (smoothAt μ p.1.n h) (smoothAt μ p.2.n h) (W v) v := by
    filter_upwards [hw v] with x hx
    simpa only [Arc.gramWeight,div_eq_inv_mul] using hx
  refine ⟨⟨W v,hf⟩,?_⟩
  intro F hF T hT
  have he : F = W v := by
    apply Lp.ext
    filter_upwards [hF,hf] with x hx hy
    exact hx.trans hy.symm
  rw [he,hT.unique hn]
  exact (hb v hv.test).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
    (add_nonneg (window_nonneg _ _ _ _) ((norm_nonneg _).trans (qMass_norm v hv.1))))

/- No symmetry or positivity of the spatial input cutoff is used.
Continuity, compact support and the unit value on the test ball suffice. -/
set_option maxHeartbeats 1600000 in
theorem readings (P : Physics H G D S k₀ K d) (E : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G V m d) (N : MediumAt G V n d)
    (X : Exit m χ «ω» S T) (Z : Exit n χ «ω» S T)
    (hB : Causal.Fits S B) (hB' : Causal.Fits S B')
    (hd : ∀ A, 0 ≤ A → DiagonalEstimate m n B B' χ «ω» a b A)
    (hl : Continuous l) (hk : HasCompactSupport l) (hl₁ : ∀ x, ‖x‖ ≤ 5/4 → l x = 1)
    : ∃ R J : ℝ, 0 < R ∧ 0 ≤ J ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p : MediumPair,
      m h = smoothAt μ p.1.n h → n h = smoothAt μ p.2.n h →
      ∃ (Q W : LongChain.Op) (g : Reading D μ p Q W a b h R J),
        Normal D (m h) (n h) B B' χ l S a b h Q ∧
        ActsBy W (Arc.gramWeight (m h) (n h)) ∧
        ∃ (w : Weights (m h)) (z : Weights (n h)), g.χ = χ ∧
          measuresRows χ (observedPair D S h B B' w z) g.M := by
  obtain ⟨C,hC,hc⟩ := TimeGap.physical_window P E X M.motion.smooth M.admitted hB.1 hB.1 hB.2 hB.2 0
  obtain ⟨F,hF,hf⟩ := TimeGap.physical_window P E Z N.motion.smooth N.admitted
    hB'.1 hB'.1 hB'.2 hB'.2 0
  obtain ⟨R,hR,hr⟩ := hd (C+F) (add_nonneg hC hF)
  obtain ⟨E₀,he⟩ := E.profile.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport
    E.profile.compact.norm
  refine ⟨R,‖χ E₀‖,hR,norm_nonneg _,?_⟩
  filter_upwards [hr,M.admitted,N.admitted,hc,hf,self_mem_nhdsWithin]
    with h hr hm hn hc hf hh p hm' hn'
  have hp : 0 < h := hh
  obtain ⟨⟨w⟩,hw⟩ := hc
  obtain ⟨⟨z⟩,hz⟩ := hf
  have hu := positive_rows P.classical P.lower P.radius P.cuts hm.2 hm.1
  have hv := positive_rows P.classical P.lower P.radius P.cuts hn.2 hn.1
  have cm := hm.1.1.continuous
  have cn := hn.1.1.continuous
  have hprof := observed_profile E.profile (observed_positive P.cuts hm.2 w hB.1 hp cm hu)
    (observed_positive P.cuts hn.2 z hB'.1 hp cn hv)
  obtain ⟨A,hA,_,hnorm⟩ := hr (observedPair D S h B B' w z) hprof
    (fun x hx => trace_zero hB.1 hp w _ hx)
    (by simpa only [Nat.cast_zero] using! widen_loss (hw w) (le_add_of_nonneg_right hF) hp)
    (by simpa only [Nat.cast_zero] using! widen_loss (hz z) (le_add_of_nonneg_left hC) hp)
  obtain ⟨W,_,hW⟩ := weight_map cm cn P.lower hm.1.2.1 hn.1.2.1
  let κ : SpatialKernel := fun _ _ => 1
  let Y := inputRows h κ l (m h) (n h) (D.r (m h)) (D.r (n h))
  obtain ⟨hY,J,hJ⟩ := input_profile hp cm cn hl hk hu hv E.profile κ
  have hs : ∀ x ∉ tsupport l, ∀ E, Y.1 E x = 0 ∨ Y.2 E x = 0 := by
    intro x hx E
    left
    simp [Y,inputRows,maskPair,plane_mask_row,image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨L,hL⟩ := create_measurement a b hY hk.isCompact hs
  let Q := gramOperator h A L
  let g : GramBranch Q W a b h :=
    ⟨A,L,m h,n h,l,κ,χ,D.r (m h),D.r (n h),J,
      fun x => P.lower.trans_le (hm.1.2.1 x),fun x => P.lower.trans_le (hn.1.2.1 x),
      hW,hl₁,E.profile.smooth.continuous,hL,hY,hJ,rfl⟩
  have heg (E : ℝ) (_ : E ∈ Icc (a^2) (b^2)) : |g.χ E| ≤ ‖χ E₀‖ := by
    simpa only [Real.norm_eq_abs] using he E
  let r : Reading D μ p Q W a b h R ‖χ E₀‖ :=
    ⟨g,hnorm,heg,congrArg D.r hm',congrArg D.r hn'⟩
  exact ⟨Q,W,r,⟨w,z,gram_acts hp hA hL⟩,hW,w,z,rfl,hA⟩

end Physical

section Families
open Helmholtz.Paper.SmoothRows (rho)
variable {A : Set Medium} {G G' : Set Arc.Coeff} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {H : Radial.Profile}
    {l u J S K k₀ d a b R W T δ t γ τ s r V : ℝ}
    {χ «ω» ϑ α : ℝ → ℝ} {«λ₀» : Plane → ℝ} {B B' : Symbol}
    {Z : Set Phase} {z : Phase} {w f : Arc.Coeff}

/-- The common source prior is a disjunction at each coefficient. -/
theorem mixed_band (E : Arc.Experiment A G G' μ H D l u J S K k₀ d)
    (ha : 0 < a) (hb : a ≤ b) (hR : 0 ≤ R)
    (hp : ∀ v ∈ A, Sobolev (5/2) R v ∨ Coefficient v.n W) :
    Arc.PhysicalBand D μ A G' S K k₀ d a b := by
  refine E.band ha hb (show 0 ≤ max (3*R) W from
    (show 0 ≤ 3*R by positivity).trans (le_max_left _ _)) ?_
  intro v hv h hh
  have ht := Real.rpow_nonneg hh.le rho
  rcases hp v hv with hs|hc
  · obtain ⟨q,hq,hbound⟩ := physical_perturbation E.flight.unit hR hh hs
      (E.co.first _ (E.co.incl hv)).bound
    exact Or.inr ⟨q,hq,hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg ht _))⟩
  exact Or.inl (fun x => (mollify_sup E.flight.unit hc ht x).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/- Corrections along any two scale-indexed paths. The type of regularity
may change with h on either path. The cost is independent of h and v. -/
set_option maxHeartbeats 3300000 in
theorem along (E : Arc.Experiment A G G' μ H D l u J S K k₀ d)
    (hR : 0 ≤ R) (hp : ∀ v ∈ A, Sobolev (5/2) R v ∨ Coefficient v.n W)
    (hband : Arc.PhysicalBand D μ A G' S K k₀ d a b)
    (hb : TimeGap.Band χ «ω» a b T) (hω : Clock «ω» T)
    (hϑ : Profile ϑ) (hd : 0 < δ)
    (hone : ∀ e ∈ Icc (a^2) (b^2), ∀ s, |s-e| < δ → ϑ s = 1)
    (hl : Continuous «λ₀») (hk : HasCompactSupport «λ₀»)
    (hl₁ : ∀ x, ‖x‖ ≤ 5/4 → «λ₀» x = 1)
    (chain : Early.ChainReady w Z T t)
    (hz : z ∈ Z) (hB : Causal.Fits S B) (hB' : Causal.Fits S B')
    (hb₁ : near B z t) (hb₂ : near B' z t)
    (σ : ℝ → MediumPair) (hσ : ∀ h, (σ h).1 ∈ A ∧ (σ h).2 ∈ A)
    {m n : ℝ → Arc.Coeff} {L L' : Symbol}
    (hm : ∀ h, m h = smoothAt μ (σ h).1.n h)
    (hn : ∀ h, n h = smoothAt μ (σ h).2.n h)
    (M : MediumAt G' (regularized μ G) m d) (N : MediumAt G' (regularized μ G) n d)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w t ∧ C1Close (n h) w t)
    (X : Early.Leg D m χ «ω» L S a b T) (Y : Early.Leg D n χ «ω» L' S a b T)
    (U : Exit m ϑ «ω» S T) (U' : Exit n ϑ «ω» S T)
    (hdiag : ∀ A, 0 ≤ A → DiagonalEstimate m n B B' χ «ω» a b A) :
    ∃ C₀ : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ C₀, Conclusion D μ (σ h) B B' χ «λ₀» S a b h C := by
  have ht := chain.pos
  let ε := t / (16*π)
  have he : 0 < ε := by unfold ε; positivity
  have he' : 8*π*ε < t := by
    rw [show 8*π*ε = t/2 by unfold ε; field_simp; ring]
    exact half_lt_self ht
  obtain ⟨u₀⟩ := shape_exists
  obtain ⟨F,hF⟩ := u₀.choose (mul_pos turn_pos he)
  obtain ⟨J₁,c₁,hJ₁,_,hw⟩ := source_if (p:=fun h => (σ h).1)
    E.reference.classical E.physics E.size hb.pos hb.order hϑ hd hone hω U M F E.flight.unit W hm
  obtain ⟨J₂,c₂,hJ₂,_,hw'⟩ := source_if (p:=fun h => (σ h).2)
    E.reference.classical E.physics E.size hb.pos hb.order hϑ hd hone hω U' N F E.flight.unit W hn
  obtain ⟨b₀,hb₀⟩ := hband
  let C := max (max (max 1 (K*b)) (F.cost W))
    (max (max c₁ c₂) (max b₀ ((turn*ε)^(-1/4:ℝ))))
  have hc : max (max (max 1 (K*b)) (F.cost W))
      (max (max c₁ c₂) (max b₀ ((turn*ε)^(-1/4:ℝ)))) ≤ C := le_rfl
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc,hk₀⟩,hf⟩,⟨⟨hc₁,hc₂⟩,hc₀,hε⟩⟩ := hc
  have left := paired_uniform E.reference.calculus chain hω.length M.motion N.motion
    hclose u₀ he he' hb.profile hϑ hB.1 hB'.1 X.fits.1 hJ₁ hJ₁ Y.fits.1 hz hb₁ hb₂
  have right := paired_uniform E.reference.calculus chain hω.length N.motion M.motion
    (hclose.mono fun _ h => h.symm) u₀ he he' hb.profile hϑ hB'.1 hB.1
    Y.fits.1 hJ₂ hJ₂ X.fits.1 hz hb₂ hb₁
  obtain ⟨x,hx₀,hx⟩ := paired_direction (v:=fun h => (σ h).1.n) (w:=fun h => (σ h).2.n)
    X Y hω hB hB' hm hn left (hw.mono fun _ h => h C hc₁) false
  obtain ⟨y,_,hy⟩ := paired_direction (v:=fun h => (σ h).2.n) (w:=fun h => (σ h).1.n)
    Y X hω hB' hB hn hm right (hw'.mono fun _ h => h C hc₂) true
  let A₀ := max (max x y) (rawCost W)
  have hxy : max x y ≤ A₀ := le_max_left _ _
  have hx' := (le_max_left x y).trans hxy
  have hy' := (le_max_right x y).trans hxy
  have ha := hx₀.trans hx'
  obtain ⟨X₀⟩ := X.exit
  obtain ⟨Y₀⟩ := Y.exit
  obtain ⟨P,B₀,hP,hB₀,hread⟩ :=
    readings (μ:=μ) E.physics hb M N X₀ Y₀ hB hB' hdiag hl hk hl₁
  obtain ⟨I,hI,hi⟩ := split_cost_exists
  let Ω := Metric.closedBall (0:Plane) S
  refine ⟨cost P a b B₀ I K C R T A₀ Ω,?_⟩
  filter_upwards [hread,hx,hy,hb₀,Late.small_radius] with h hr hx hy hu hs c hcost
  obtain ⟨Q,V,g,hnormal,hweight,ω₁,ω₂,hχ,hM⟩ := hr (σ h) (hm h) (hn h)
  have r := hu C hc₀ (σ h) (hσ h).1 (hσ h).2
  have a₁ (hcoeff : Coefficient (σ h).1.n W) :
      Nonempty (Arm D μ u₀ F false (σ h).1.n (σ h).2.n T h A₀ C Ω g.χ g.M) := by
    rw [hχ]
    exact hx A₀ hx' hcoeff ω₁ ω₂ _ hM
  have a₂ (hcoeff : Coefficient (σ h).2.n W) :
      Nonempty (Arm D μ u₀ F true (σ h).2.n (σ h).1.n T h A₀ C Ω g.χ g.M) := by
    rw [hχ]
    exact hy A₀ hy' hcoeff ω₂ ω₁ _ hM
  rw [hm h,hn h] at hnormal hweight
  refine conclude hnormal hweight hcost ?_
  intro v hv
  exact mixed E.physics.classical g r he ha hF (isCompact_closedBall _ _) hc hk₀ hB₀ hP.le
    hs.2 hf (le_max_right _ _) hε hI hi hR (E.co.first _ (E.co.incl (hσ h).1)).bound
    (E.co.first _ (E.co.incl (hσ h).2)).bound (hp _ (hσ h).1) (hp _ (hσ h).2) a₁ a₂ hv
end Families

section Uniformity
variable {A : Set Medium} {G G' : Set Arc.Coeff} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {H : Radial.Profile}
    {l u J S K k₀ d a b R W ε : ℝ} {χ : ℝ → ℝ}
    {Z : Set Phase} {w : Arc.Coeff}

/-- The coefficient and support radii are selected before either
symbol. The constant and threshold are uniform in both original
coefficients after fixing the two symbols and the input cutoff. -/
def UniformAt (D : Operators) (μ : Measure Plane) (A : Set Medium) (w : Arc.Coeff)
    (Z : Set Phase) (χ : ℝ → ℝ) (S a b : ℝ) : Prop :=
  ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
    ∀ z ∈ Z, ∀ B B' : Symbol, Pure B → Pure B' → near B z η → near B' z η →
      ∀ l : Plane → ℝ, Continuous l → HasCompactSupport l →
        (∀ x, ‖x‖ ≤ 5/4 → l x = 1) →
        ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
          ∀ h : ℝ, 0 < h → h < h₀ →
            ∀ p q : Medium, p ∈ A → q ∈ A → C1Close p.n w ε → C1Close q.n w ε →
              Conclusion D μ (p,q) B B' χ l S a b h C

theorem orbit (E : Arc.Experiment A G G' μ H D l u J S K k₀ d)
    (hw : w ∈ G) (he : 0 < ε) (he₁ : ε ≤ 1) (he₂ : ε ≤ l/2)
    (σ : ℝ → Medium) (hσ : ∀ h, σ h ∈ A) (hclose : ∀ h, C1Close (σ h).n w (ε/2)) :
    let m := fun h => smoothAt μ (σ h).n h
    Nonempty (MediumAt G' (regularized μ G) m d) ∧
    Early.Range m (l/2) (2*u) (Early.gradCap l u) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w ε := by
  let m := fun h => smoothAt μ (σ h).n h
  obtain ⟨t,ht,hs⟩ := E.co.uniform E.flight.unit (half_pos he)
  have near₀ : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
      with h hh hu
    exact Arc.close_mono (Arc.close_triangle
      (hs h hh (show h < t from hu).le _ (E.co.incl (hσ h))) (hclose h)) (by linarith)
  refine ⟨E.flight.motion (fun h => ⟨σ h,hσ h⟩),?_,near₀⟩
  filter_upwards [near₀] with h hc x
  have hgrad := (E.co.bounds hw).grad x
  have hupper := (E.co.first w hw).bound x
  have hcap := E.co.cap
  have hlo := E.co.floor w hw x
  have hx := hc x
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith [(abs_le.mp hx.1).1]
  · linarith [(abs_le.mp hx.1).2,le_abs_self (w x)]
  unfold Early.gradCap
  linarith [hx.2,norm_sub_norm_le (fderiv ℝ (m h) x) (fderiv ℝ w x)]

set_option maxHeartbeats 4200000 in
theorem lemma_4_7_experiment (E : Arc.Experiment A G G' μ H D l u J S K k₀ d)
    (hR : 0 ≤ R) (hp : ∀ v ∈ A, Sobolev (5/2) R v ∨ Coefficient v.n W)
    (hw : w ∈ G) (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0)
    (hS : ∀ z ∈ Z, ‖z.1‖+2 ≤ S) (hχ : Energy χ a b) :
    UniformAt D μ A w Z χ S a b := by
  classical
  obtain ⟨ψ,hψ,he⟩ := same_band hχ
  obtain ⟨C,hC,grad⟩ := E.poisson
  obtain ⟨T,«ω»,ϑ,δ,hω,hϑ,hδ,hone,hleg⟩ :=
    Early.choose_green E.reference E.physics hχ hψ he E.finite E.escape E.size grad hC
  have hband := mixed_band E hχ.pos hχ.order hR hp
  obtain ⟨r,V,hr,hV,hbox⟩ := momentum_caps hk hz
  have hl := E.co.lower
  have hu := hl.trans_le E.co.upper
  have hJ := Early.grad_pos hu l
  let D₀ := Early.duration (l/2) (2*u) (Early.gradCap l u) (r/2) (2*V) 1
  have hD : 0 < D₀ :=
    Early.duration_pos (half_pos hl) (by positivity) hJ (half_pos hr) (by positivity) zero_lt_one
  obtain ⟨α,hα⟩ := Early.choose_split hω (half_pos hD)
  obtain ⟨f,d₀,γ,s,t,hwin,chain⟩ := shared_window E.co hw (E.geo w hw) hk hr
    (fun z hz => (hbox z hz).1) (show 1 < S by linarith [E.size]) (half_pos hD) T
  let ε := min (min 1 (l/2)) (min d₀ t)
  let η := min (min s t) (min 1 (aperture r 2))
  have he₀ : 0 < ε :=
    lt_min (lt_min zero_lt_one (half_pos hl)) (lt_min hwin.radius chain.pos)
  have hη : 0 < η :=
    lt_min (lt_min hwin.small chain.pos) (lt_min zero_lt_one (by unfold aperture; positivity))
  have hε : ε ≤ min (min 1 (l/2)) (min d₀ t) := le_rfl
  have hη' : η ≤ min (min s t) (min 1 (aperture r 2)) := le_rfl
  simp only [le_min_iff] at hε hη'
  obtain ⟨⟨hε₁,hε₂⟩,hε₃,hε₄⟩ := hε
  obtain ⟨⟨hη₁,hη₂⟩,hη₃,hη₄⟩ := hη'
  refine ⟨ε/2,η,half_pos he₀,hη,?_⟩
  intro z hz' B B' hB hB' hb hb' «λ₀» hLambda hLambdak hLambda₁
  have hfit := fit hB hb hη₃ (hS z hz')
  have hfit' := fit hB' hb' hη₃ (hS z hz')
  obtain ⟨hcut,hend'⟩ := pair_cutoffs hχ.profile hr hV (hbox z hz') hη₄ hB hB' hb hb'
  let P := {p : MediumPair | p.1 ∈ A ∧ p.2 ∈ A ∧
    C1Close p.1.n w (ε/2) ∧ C1Close p.2.n w (ε/2)}
  let Q := fun (p : P) (h c : ℝ) (_ : ℕ) => Conclusion D μ p.val B B' χ «λ₀» S a b h c
  have route : ∀ σ : ℝ → P, ∃ c₀ : ℝ, ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ c : ℝ, c₀ ≤ c → Q (σ h) h c k := by
    intro σ
    let m := fun h => smoothAt μ (σ h).val.1.n h
    let n := fun h => smoothAt μ (σ h).val.2.n h
    obtain ⟨⟨M⟩,hm,hm'⟩ := orbit E hw he₀ hε₁ hε₂ (fun h => (σ h).val.1)
      (fun h => (σ h).property.1) (fun h => (σ h).property.2.2.1)
    obtain ⟨⟨N⟩,hn,hn'⟩ := orbit E hw he₀ hε₁ hε₂ (fun h => (σ h).val.2)
      (fun h => (σ h).property.2.1) (fun h => (σ h).property.2.2.2)
    obtain ⟨L,X,⟨U⟩⟩ := hleg M
    obtain ⟨L',Y,⟨U'⟩⟩ := hleg N
    have close {ρ : ℝ} (hρ : ε ≤ ρ) :
        ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w ρ ∧ C1Close (n h) w ρ :=
      (hm'.and hn').mono fun _ h => ⟨Arc.close_mono h.1 hρ,Arc.close_mono h.2 hρ⟩
    have hleft : Late.Inside S B := fun x hx => by linarith [hfit.2 x hx]
    have hright : Late.Inside S B' := fun x hx => by linarith [hfit'.2 x hx]
    have stage : Late.Stage w f Z S (D₀/2) T d₀ γ s m n χ «ω» α B B' z :=
      ⟨E.reference.calculus,⟨M.motion⟩,⟨N.motion⟩,close hε₃,hχ.profile,hα.toTime,hwin,
        hz',by linarith [hS z hz'],hB,hB',hleft,fun x hx => (hb x hx).trans hη₁,
        fun x hx => (hb' x hx).trans hη₁⟩
    have loc := Early.uniform_local E.reference.calculus M.motion N.motion (half_pos hl)
      (by positivity : 0 < 2*u) hJ hm hn hχ.profile hcut hend'
    have htime (t : ℝ) (ht : shortWeight «ω» α t ≠ 0) : |t| ≤ 2*π*(D₀/(2*π)) := by
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π ≠ 0)]
      linarith [hα.stop t ht]
    have hdiag := paired_diagonal Early.bilinear stage hright loc
      (hα.zero (half_pos hD)) htime (hχ.band hω)
    obtain ⟨c,hc⟩ := along E hR hp hband (hχ.band hω) hω hϑ hδ hone hLambda hLambdak hLambda₁
      chain hz' hfit hfit' (fun x hx => (hb x hx).trans hη₂)
      (fun x hx => (hb' x hx).trans hη₂) (fun h => (σ h).val)
      (fun h => ⟨(σ h).property.1,(σ h).property.2.1⟩) (fun _ => rfl) (fun _ => rfl)
      M N (close hε₄) X Y U U' hdiag
    exact ⟨c,fun _ => hc⟩
  obtain ⟨c,hc,huniform⟩ := Late.common_cost (Q:=Q) route
  obtain ⟨h₀,hh₀,hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (huniform 0)
  exact ⟨c,h₀,hc,hh₀,fun h hh hsmall p q h₁ h₂ h₃ h₄ =>
    hbound (show h ∈ Ioo 0 h₀ from ⟨hh,hsmall⟩) ⟨(p,q),h₁,h₂,h₃,h₄⟩⟩

#print axioms lemma_4_7_experiment
end Uniformity

section Prior
open Helmholtz.Nontrapping.PhysicalPrior (C11)
open Helmholtz.HourD (OpticalFacts Escapes limits JetLip raw_lip sobolev_limit
  limit_value BesselNormalization CoreOptics)
open Helmholtz.Concentration.Virial (convergesC1)
variable {A : Set Medium} {l u M R S : ℝ} {Y : Radial.Profile}
    {Z : Set Phase} {w : Arc.Coeff}

theorem prior_up {m : Arc.Coeff} {c c' p p' : ℝ}
    (h : MediumBound m c ∧ (Coefficient m p ∨ Sobolev52 m p))
    (hc : c ≤ c') (hp : p ≤ p') :
    MediumBound m c' ∧ (Coefficient m p' ∨ Sobolev52 m p') := by
  refine ⟨⟨h.1.pos.trans_le hc,h.1.cont,fun x => (h.1.band x).trans hc,
    fun x y => (h.1.lip x y).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
    h.1.flat⟩,?_⟩
  rcases h.2 with h|⟨v,w,hv,hw,hb⟩
  · exact Or.inl ⟨h.one.trans hp,h.diff,h.pos,fun x => (h.upper x).trans hp,
      fun x => (h.inv x).trans hp,fun x => (h.grad x).trans hp,
      fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))⟩
  exact Or.inr ⟨v,w,hv,hw,hb.trans hp⟩

theorem mixed_prior (o : OpticalFacts)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hp : ∀ n ∈ A, Sobolev (5/2) R n ∨ C11 M n) :
    PriorClass A ∧ ∃ W : ℝ, ∀ n ∈ A, Sobolev (5/2) R n ∨ Coefficient n.n W := by
  let A₁ := {n ∈ A | Sobolev (5/2) R n}
  let A₂ := {n ∈ A | C11 M n}
  have hu₁ : ∀ n ∈ A₁, ∀ x, l ≤ n.n x ∧ n.n x ≤ u := fun n hn => hu n hn.1
  have hu₂ : ∀ n ∈ A₂, ∀ x, l ≤ n.n x ∧ n.n x ≤ u := fun n hn => hu n hn.1
  obtain ⟨c,p,hc,hp₁,h₁⟩ := prior_h52_class o hu₁ hR (fun _ h => h.2)
  obtain ⟨c',p',_,_,h₂⟩ := prior_c11_class hl hu₂ hM (fun _ h => h.2)
  obtain ⟨W,_,hw⟩ := c11_coefficients hl hu₂ hM (fun _ h => h.2)
  constructor
  · refine ⟨max c c',max p p',hc.trans (le_max_left _ _),hp₁.trans (le_max_left _ _),?_⟩
    intro n hn
    rcases hp n hn with h|h
    · exact prior_up (h₁ n ⟨hn,h⟩) (le_max_left _ _) (le_max_left _ _)
    exact prior_up (h₂ n ⟨hn,h⟩) (le_max_right _ _) (le_max_right _ _)
  exact ⟨W,fun n hn => (hp n hn).imp_right fun h => hw n ⟨hn,h⟩⟩

/-- A C¹ limit inherits one of the two priors. The indices need not
be preassigned to a single branch on the original sequence. -/
theorem mixed_dynamics (o : OpticalFacts) (hl : 0 < l)
    (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) (he : Escapes A)
    (hM : 0 ≤ M) (hp : ∀ n ∈ A, Sobolev (5/2) R n ∨ C11 M n)
    (hw : w ∈ limits A l u) : Arc.Dynamics w := by
  classical
  have hd := hw.1
  obtain ⟨v,hv,ht⟩ := hw.2.2
  by_cases hc : ∀ j : ℕ, ∃ i, j ≤ i ∧ C11 M (v i)
  · choose σ hσ h using hc
    have htop : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
    have hlim : convergesC1 (fun i => (v (σ i)).n) w :=
      fun δ hδ => htop.eventually (ht δ hδ)
    exact Arc.limit_dynamics o hl he hw (JetLip.limit hd
      (fun i => raw_lip hM (h i)) hlim).metric
  push_neg at hc
  obtain ⟨N,hN⟩ := hc
  let σ := fun i : ℕ => N+i
  have hσ : ∀ i, i ≤ σ i := fun i => Nat.le_add_left i N
  have htop : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  have hlim : convergesC1 (fun i => (v (σ i)).n) w :=
    fun δ hδ => htop.eventually (ht δ hδ)
  have hs (i : ℕ) : Sobolev (5/2) R (v (σ i)) :=
    (hp _ (hv (σ i))).resolve_right (hN _ (Nat.le_add_right N i))
  exact Arc.limit_dynamics o hl he hw (sobolev_limit (v:=fun i => v (σ i)) hd.continuous
    (fun i x => (hu _ (hv (σ i)) x).2) hlim hs)

theorem closure_member (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u)
    (hd : ContDiff ℝ 1 w)
    (hc : ∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) :
    w ∈ limits A l u := by
  refine ⟨hd,?_,hc⟩
  obtain ⟨v,hv,ht⟩ := hc
  exact fun x => ⟨ge_of_tendsto (limit_value ht x) (Eventually.of_forall
    fun i => (hu _ (hv i) x).1),le_of_tendsto (limit_value ht x) (Eventually.of_forall
    fun i => (hu _ (hv i) x).2)⟩

/-- One family of actual cut resolvents and total fields serves every
reference in the C¹ closure and every positive energy band. -/
def MeasuredFamily (A : Set Medium) (l u : ℝ) (Y : Radial.Profile) (Z : Set Phase) : Prop :=
  ∃ (S : ℝ) (U : Set Arc.Coeff) (D : Operators) (V J K : ℝ),
    5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
    Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2) ∧
    ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
      (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
      ∀ (a b : ℝ) (χ : ℝ → ℝ), Energy χ a b →
        UniformAt D Arc.stencilLaw A w Z χ S a b

theorem lemma_4_7_physical (o : OpticalFacts) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (ac : Arc.Analytical Y)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) (he : Escapes A)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hp : ∀ n ∈ A, Sobolev (5/2) R n ∨ C11 M n)
    (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    MeasuredFamily A l u Y Z := by
  obtain ⟨S,hS⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (fun z : Phase => z.1) Z from continuous_fst.continuousOn)
  let S₀ := max 5 (S+2)
  have hs : 5 ≤ S₀ := le_max_left _ _
  have hs' (z) (h : z ∈ Z) : ‖z.1‖+2 ≤ S₀ :=
    (add_le_add (hS _ h) le_rfl).trans (le_max_right _ _)
  obtain ⟨pr,W,hW⟩ := mixed_prior o hl hu hM hR hp
  obtain ⟨U,D,V,J,K,E⟩ := Arc.experiment o c hj ac Arc.seed_kernel hl hu he hs
    zero_lt_one pr (fun _ hw => mixed_dynamics o hl hu he hM hp hw)
  refine ⟨S₀,U,D,V,J,K,hs,hs',E,?_⟩
  intro w hd hc a b χ hχ
  exact lemma_4_7_experiment E hR hW (closure_member hu hd hc) hk hz hs' hχ

open Helmholtz.StaticConstruction.Standard
open Helmholtz.Paper.Window (HankelProfile)

/-- Main entry, with the same classical inputs as the nontrapping
stability proof. The low regularity alternatives are local to n. -/
theorem lemma_4_7 {Q : Quantizer} (o : CoreOptics) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (lo : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (Y 0) F)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) (he : Escapes A)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hp : ∀ n ∈ A, Sobolev (5/2) R n ∨ C11 M n)
    (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    MeasuredFamily A l u Y Z :=
  lemma_4_7_physical o.expand c hj (Helmholtz.Main.analytical p z f t lo speed lap spec hankel)
    hl hu he hM hR hp hk hz

#print axioms lemma_4_7_physical
#print axioms lemma_4_7
end Prior

section ComplexSymbols
open Helmholtz.Direct.Cut (Synthesis)
open scoped InnerProduct

abbrev CSymbol := Plane → Plane → ℂ
def rePart (B : CSymbol) : Symbol := fun x ξ => (B x ξ).re
def imPart (B : CSymbol) : Symbol := fun x ξ => (B x ξ).im

def CPure (B : CSymbol) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry B) ∧ HasCompactSupport (Function.uncurry B)

def cNear (B : CSymbol) (z : Phase) (η : ℝ) : Prop :=
  ∀ y ∈ tsupport (Function.uncurry B), dist y z ≤ η

variable {B B' : CSymbol} {z : Phase} {η : ℝ}

theorem CPure.rePart (h : CPure B) : Pure (Measured.rePart B) :=
  ⟨Complex.reCLM.contDiff.comp h.1,h.2.comp_left (g:=Complex.re) rfl⟩

theorem CPure.imPart (h : CPure B) : Pure (Measured.imPart B) :=
  ⟨Complex.imCLM.contDiff.comp h.1,h.2.comp_left (g:=Complex.im) rfl⟩

theorem cNear.rePart (h : cNear B z η) : near (Measured.rePart B) z η :=
  fun x hx => h x (tsupport_comp_subset (g:=Complex.re) rfl (Function.uncurry B) hx)

theorem cNear.imPart (h : cNear B z η) : near (Measured.imPart B) z η :=
  fun x hx => h x (tsupport_comp_subset (g:=Complex.im) rfl (Function.uncurry B) hx)

/-- The observed angular row is conjugate-linear in the symbol.
The scalar density is conjugate-linear in its first angular row. -/
def cObserved {m : Arc.Coeff} (w : Weights m) (h : ℝ) (V : ℝ → Synthesis)
    (S : ℝ) (B : CSymbol) : ResolvingRows := fun E x =>
  observed w h V S (rePart B) E x - Complex.I • observed w h V S (imPart B) E x

def cObservedPair (D : Operators) (S h : ℝ) (B J : CSymbol) {u v : Plane → ℝ}
    (w : Weights u) (z : Weights v) : FieldPair :=
  (cObserved w h (D.V u) S B,cObserved z h (D.V v) S J)
end ComplexSymbols

section ComplexAction
open Helmholtz.Paper.SmoothRows (gram)
open scoped InnerProduct
variable {a b h S : ℝ} {χ : ℝ → ℝ} {R R' R'' T : FieldPair} {Q Q' : LongChain.Op}

/-- The symbol B₁ + iB₂ gives this angular representative. -/
def rowJoin (u v : ResolvingRows) : ResolvingRows :=
  fun E x => u E x - Complex.I • v E x

def opJoin (Q Q' : LongChain.Op) : LongChain.Op := Q + Complex.I • Q'

theorem opJoin_bound {C C' X : ℝ} {F : Signal}
    (h₁ : ‖Q F‖ ≤ C * Real.sqrt h * X)
    (h₂ : ‖Q' F‖ ≤ C' * Real.sqrt h * X) :
    ‖opJoin Q Q' F‖ ≤ (C+C') * Real.sqrt h * X := by
  rw [opJoin,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
  rw [norm_smul,Complex.norm_I,one_mul]
  exact h₂

theorem opJoin_kernel {K L : SpatialKernel} (h₁ : kernelAction Q K) (h₂ : kernelAction Q' L) :
    kernelAction (opJoin Q Q') (fun x y => K x y + Complex.I * L x y) := by
  simpa only [opJoin,neg_smul,neg_mul,sub_neg_eq_add] using
    (subtract_kernel h₁ (scale_kernel h₂ (-Complex.I)))

theorem rowJoin_positive {u v : ResolvingRows} (hu : positiveRows u) (hv : positiveRows v) :
    positiveRows (rowJoin u v) := by
  intro x hx
  exact (hu x hx).sub ((continuousAt_const (y:=Complex.I)).smul (hv x hx))

theorem density_sum (h : ℝ) (r s t : CircleL2) :
    densityPair h (r - Complex.I • s) t =
      densityPair h r t + Complex.I * densityPair h s t := by
  unfold densityPair gram
  rw [inner_sub_left,inner_smul_left,Complex.conj_I]
  ring

def energyFiber (h : ℝ) (χ : ℝ → ℝ) (R T : FieldPair) (x y : Plane) (E : ℝ) : ℂ :=
  (χ E:ℂ)^2 * densityPair h (R.1 E x) (T.1 E y) * densityPair h (R.2 E x) (T.2 E y)

def PositivePair (R : FieldPair) : Prop := positiveRows R.1 ∧ positiveRows R.2

theorem energy_integrable (hχ : Energy χ a b) (hr : PositivePair R) (ht : PositivePair T)
    (h : ℝ) (x y : Plane) : Integrable (energyFiber h χ R T x y) (bandMeasure a b) := by
  change IntegrableOn _ (Icc (a^2) (b^2)) volume
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro E hE
  have hp : 0 < E := (sq_pos_of_pos hχ.pos).trans_le hE.1
  have hc {r : ResolvingRows} (h : positiveRows r) (x : Plane) :
      ContinuousAt (fun t => r t x) E :=
    (h (x,E) hp).comp (continuousAt_const.prodMk continuousAt_id)
  have hd {r s : ResolvingRows} (hr : positiveRows r) (hs : positiveRows s) :
      ContinuousAt (fun t => densityPair h (r t x) (s t y)) E := by
    unfold densityPair gram
    exact (((hc hr x).inner (hc hs y)).div_const _).div_const _
  have hw : ContinuousAt (fun t => (χ t:ℂ)^2) E :=
    (Complex.continuous_ofReal.comp hχ.profile.smooth.continuous).continuousAt.pow 2
  exact ((hw.mul (hd hr.1 ht.1)).mul (hd hr.2 ht.2)).continuousWithinAt

/-- Split a complex symbol under the energy integral. Each summand
is integrable on the actual spectral band, including its endpoints. -/
theorem join_product (hχ : Energy χ a b) (hr : PositivePair R) (hr' : PositivePair R')
    (ht : PositivePair T)
    (hq : kernelAction Q (productKernel a b h χ R T))
    (hq' : kernelAction Q' (productKernel a b h χ R' T))
    (hf : ∀ x y E, energyFiber h χ R'' T x y E =
      energyFiber h χ R T x y E + Complex.I * energyFiber h χ R' T x y E) :
    kernelAction (opJoin Q Q') (productKernel a b h χ R'' T) := by
  apply equal_kernel (opJoin_kernel hq hq')
  intro x y
  have he : energyFiber h χ R'' T x y =
      fun E => energyFiber h χ R T x y E + Complex.I * energyFiber h χ R' T x y E :=
    funext (hf x y)
  change (h:ℂ)^2 * (∫ E, energyFiber h χ R T x y E ∂bandMeasure a b) +
      Complex.I * ((h:ℂ)^2 * ∫ E, energyFiber h χ R' T x y E ∂bandMeasure a b) =
    (h:ℂ)^2 * (∫ E, energyFiber h χ R'' T x y E ∂bandMeasure a b)
  rw [he,integral_add (energy_integrable hχ hr ht h x y)
    ((energy_integrable hχ hr' ht h x y).const_mul Complex.I),integral_const_mul]
  ring

theorem join_left {r s t : ResolvingRows} (hχ : Energy χ a b)
    (hr : positiveRows r) (hs : positiveRows s) (ht : positiveRows t) (hT : PositivePair T)
    (hq : kernelAction Q (productKernel a b h χ (r,t) T))
    (hq' : kernelAction Q' (productKernel a b h χ (s,t) T)) :
    kernelAction (opJoin Q Q') (productKernel a b h χ (rowJoin r s,t) T) := by
  refine join_product hχ ⟨hr,ht⟩ ⟨hs,ht⟩ hT hq hq' ?_
  intro x y E
  simp only [energyFiber,rowJoin,density_sum]
  ring

theorem join_right {r s t : ResolvingRows} (hχ : Energy χ a b)
    (hr : positiveRows r) (hs : positiveRows s) (ht : positiveRows t) (hT : PositivePair T)
    (hq : kernelAction Q (productKernel a b h χ (t,r) T))
    (hq' : kernelAction Q' (productKernel a b h χ (t,s) T)) :
    kernelAction (opJoin Q Q') (productKernel a b h χ (t,rowJoin r s) T) := by
  refine join_product hχ ⟨ht,hr⟩ ⟨ht,hs⟩ hT hq hq' ?_
  intro x y E
  simp only [energyFiber,rowJoin,density_sum]
  ring

end ComplexAction

section ComplexConclusions
variable {D : Operators} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {m n : Arc.Coeff} {G : Set Arc.Coeff} {H : Radial.Profile}
    {a b S K d k₀ h C D₁ D₂ D₃ : ℝ} {χ : ℝ → ℝ} {l : Plane → ℝ}
    {B B' : CSymbol} {Q V W T : LongChain.Op} {p : MediumPair}

/-- The literal product kernel. The four-term decomposition is proved
below and is not part of the definition of the complex operator. -/
def CNormal (D : Operators) (m n : Arc.Coeff) (B B' : CSymbol)
    (χ : ℝ → ℝ) (l : Plane → ℝ) (S a b h : ℝ) (Q : LongChain.Op) : Prop :=
  ∃ (w : Weights m) (z : Weights n),
    kernelAction Q (productKernel a b h χ (cObservedPair D S h B B' w z)
      (inputRows h (fun _ _ => 1) l m n (D.r m) (D.r n)))

theorem CNormal.unique (hq : CNormal D m n B B' χ l S a b h Q)
    (hv : CNormal D m n B B' χ l S a b h V) : Q = V := by
  obtain ⟨w,z,hw⟩ := hq
  obtain ⟨w',z',hv⟩ := hv
  rw [weights_unique w' w,weights_unique z' z] at hv
  exact kernel_unique hw hv

theorem Normal.atWeights {A A' : Symbol}
    (hq : Normal D m n A A' χ l S a b h Q) (w : Weights m) (z : Weights n) :
    kernelAction Q (productKernel a b h χ (observedPair D S h A A' w z)
      (inputRows h (fun _ _ => 1) l m n (D.r m) (D.r n))) := by
  obtain ⟨w',z',hv⟩ := hq
  rwa [weights_unique w' w,weights_unique z' z] at hv

set_option maxHeartbeats 1400000 in
theorem CNormal.of_parts (P : Physics H G D S k₀ K d)
    (hm : m ∈ G) (hn : n ∈ G) (he : Eligible d m) (he' : Eligible d n)
    (hh : 0 < h) (hχ : Energy χ a b) (hB : CPure B) (hB' : CPure B') (hl : Continuous l)
    (hq : Normal D m n (rePart B) (rePart B') χ l S a b h Q)
    (hv : Normal D m n (imPart B) (rePart B') χ l S a b h V)
    (hw : Normal D m n (rePart B) (imPart B') χ l S a b h W)
    (ht : Normal D m n (imPart B) (imPart B') χ l S a b h T) :
    CNormal D m n B B' χ l S a b h (opJoin (opJoin Q V) (opJoin W T)) := by
  obtain ⟨w,z,hq⟩ := hq
  have cm := he.1.continuous
  have cn := he'.1.continuous
  have hu := positive_rows P.classical P.lower P.radius P.cuts hm he
  have hu' := positive_rows P.classical P.lower P.radius P.cuts hn he'
  have hr := observed_positive P.cuts hm w hB.rePart hh cm hu
  have hi := observed_positive P.cuts hm w hB.imPart hh cm hu
  have hr' := observed_positive P.cuts hn z hB'.rePart hh cn hu'
  have hi' := observed_positive P.cuts hn z hB'.imPart hh cn hu'
  have hT : PositivePair (inputRows h (fun _ _ => 1) l m n (D.r m) (D.r n)) :=
    ⟨positive_mask hh cm hl hu _,positive_mask hh cn hl hu' _⟩
  exact ⟨w,z,join_right hχ hr' hi' (rowJoin_positive hr hi) hT
    (join_left hχ hr hi hr' hT hq (hv.atWeights w z))
    (join_left hχ hr hi hi' hT (hw.atWeights w z) (ht.atWeights w z))⟩

def CConclusion (D : Operators) (μ : Measure Plane) (p : MediumPair)
    (B B' : CSymbol) (χ : ℝ → ℝ) (l : Plane → ℝ) (S a b h C : ℝ) : Prop :=
  let m := smoothAt μ p.1.n h
  let n := smoothAt μ p.2.n h
  (∃ Q : LongChain.Op, CNormal D m n B B' χ l S a b h Q) ∧
  ∀ v : Signal, PaperTest v →
    (∃ F : Signal, contrastInput m n F v) ∧
    ∀ F : Signal, contrastInput m n F v →
      ∀ Q : LongChain.Op, CNormal D m n B B' χ l S a b h Q →
        ‖Q F‖ ≤ C * Real.sqrt h *
          (Helmholtz.Nontrapping.window (dataError (D.r p.1.n) (D.r p.2.n) v) a b h + qNorm v)

theorem complex_conclusion (P : Physics H G D S k₀ K d)
    (hel : ∀ m ∈ G, Eligible d m)
    (hm : smoothAt μ p.1.n h ∈ G) (hn : smoothAt μ p.2.n h ∈ G)
    (hh : 0 < h) (hχ : Energy χ a b) (hB : CPure B) (hB' : CPure B') (hl : Continuous l)
    (h₁ : Conclusion D μ p (rePart B) (rePart B') χ l S a b h C)
    (h₂ : Conclusion D μ p (imPart B) (rePart B') χ l S a b h D₁)
    (h₃ : Conclusion D μ p (rePart B) (imPart B') χ l S a b h D₂)
    (h₄ : Conclusion D μ p (imPart B) (imPart B') χ l S a b h D₃) :
    CConclusion D μ p B B' χ l S a b h ((C+D₁)+(D₂+D₃)) := by
  obtain ⟨Q,hq⟩ := h₁.1
  obtain ⟨V,hv⟩ := h₂.1
  obtain ⟨W,hw⟩ := h₃.1
  obtain ⟨T,ht⟩ := h₄.1
  have hq' := CNormal.of_parts P hm hn (hel _ hm) (hel _ hn) hh hχ hB hB' hl hq hv hw ht
  refine ⟨⟨_,hq'⟩,?_⟩
  intro v htest
  refine ⟨(h₁.2 v htest).1,?_⟩
  intro F hF A hA
  rw [hA.unique hq']
  exact opJoin_bound
    (opJoin_bound ((h₁.2 v htest).2 F hF Q hq) ((h₂.2 v htest).2 F hF V hv))
    (opJoin_bound ((h₃.2 v htest).2 F hF W hw) ((h₄.2 v htest).2 F hF T ht))

#print axioms CNormal.of_parts
end ComplexConclusions

section ComplexUniform
open Helmholtz.Nontrapping.PhysicalPrior (C11)
open Helmholtz.HourD (Escapes limits BesselNormalization CoreOptics)
open Helmholtz.Concentration.Virial (convergesC1)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Paper.Window (HankelProfile)
variable {A : Set Medium} {G U : Set Arc.Coeff} {D : Operators}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {Y : Radial.Profile}
    {l u M R S J K d k₀ a b : ℝ} {χ : ℝ → ℝ} {w : Arc.Coeff} {Z : Set Phase}

def CUniformAt (D : Operators) (μ : Measure Plane) (A : Set Medium) (w : Arc.Coeff)
    (Z : Set Phase) (χ : ℝ → ℝ) (S a b : ℝ) : Prop :=
  ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
    ∀ z ∈ Z, ∀ B B' : CSymbol, CPure B → CPure B' → cNear B z η → cNear B' z η →
      ∀ L : Plane → ℝ, Continuous L → HasCompactSupport L →
        (∀ x, ‖x‖ ≤ 5/4 → L x = 1) →
        ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
          ∀ h : ℝ, 0 < h → h < h₀ →
            ∀ p q : Medium, p ∈ A → q ∈ A → C1Close p.n w ε → C1Close q.n w ε →
              CConclusion D μ (p,q) B B' χ L S a b h C

/- Reuse the real radii, and take the minimum of the four
thresholds and the threshold giving physically admissible smoothings. -/
set_option maxHeartbeats 1200000 in
theorem UniformAt.complex (r : UniformAt D μ A w Z χ S a b)
    (E : Arc.Experiment A G U μ Y D l u J S K k₀ d) (hχ : Energy χ a b) :
    CUniformAt D μ A w Z χ S a b := by
  obtain ⟨ε,η,he,hs,hf⟩ := r
  obtain ⟨δ,hd,hmember⟩ := E.flight.member
  refine ⟨ε,η,he,hs,?_⟩
  intro z hz B B' hB hB' hn hn' L hL hK hL'
  obtain ⟨C₁,t₁,hc₁,ht₁,u₁⟩ :=
    hf z hz _ _ hB.rePart hB'.rePart hn.rePart hn'.rePart L hL hK hL'
  obtain ⟨C₂,t₂,hc₂,ht₂,u₂⟩ :=
    hf z hz _ _ hB.imPart hB'.rePart hn.imPart hn'.rePart L hL hK hL'
  obtain ⟨C₃,t₃,hc₃,ht₃,u₃⟩ :=
    hf z hz _ _ hB.rePart hB'.imPart hn.rePart hn'.imPart L hL hK hL'
  obtain ⟨C₄,t₄,hc₄,ht₄,u₄⟩ :=
    hf z hz _ _ hB.imPart hB'.imPart hn.imPart hn'.imPart L hL hK hL'
  refine ⟨(C₁+C₂)+(C₃+C₄),min δ (min (min t₁ t₂) (min t₃ t₄)),
    by positivity,lt_min hd (lt_min (lt_min ht₁ ht₂) (lt_min ht₃ ht₄)),?_⟩
  intro h hh hsmall p q hp hq hp' hq'
  simp only [lt_min_iff] at hsmall
  obtain ⟨ht,⟨h₁,h₂⟩,h₃,h₄⟩ := hsmall
  have hm : smoothAt μ p.n h ∈ U := hmember _ ⟨p,hp,rfl⟩ h ⟨hh,ht.le⟩
  have hn : smoothAt μ q.n h ∈ U := hmember _ ⟨q,hq,rfl⟩ h ⟨hh,ht.le⟩
  exact complex_conclusion (p:=(p,q)) E.physics E.flight.floor hm hn hh hχ hB hB' hL
    (u₁ h hh h₁ p q hp hq hp' hq') (u₂ h hh h₂ p q hp hq hp' hq')
    (u₃ h hh h₃ p q hp hq hp' hq') (u₄ h hh h₄ p q hp hq hp' hq')

/-- A common experiment for the real and complex symbol statements. -/
def ComplexFamily (A : Set Medium) (l u : ℝ) (Y : Radial.Profile) (Z : Set Phase) : Prop :=
  ∃ (S : ℝ) (U : Set Arc.Coeff) (D : Operators) (V J K : ℝ),
    5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
    Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2) ∧
    ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
      (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
      ∀ (a b : ℝ) (χ : ℝ → ℝ), Energy χ a b →
        UniformAt D Arc.stencilLaw A w Z χ S a b ∧
        CUniformAt D Arc.stencilLaw A w Z χ S a b

theorem MeasuredFamily.complex (r : MeasuredFamily A l u Y Z) :
    ComplexFamily A l u Y Z := by
  obtain ⟨S,U,D,V,J,K,hs,hZ,E,hf⟩ := r
  refine ⟨S,U,D,V,J,K,hs,hZ,E,?_⟩
  intro w hd hc a b χ hχ
  have hr := hf w hd hc a b χ hχ
  exact ⟨hr,hr.complex E hχ⟩

/-- Lemma 4.7 for arbitrary smooth compactly supported complex output
symbols, for all four regularity combinations of the two media. -/
theorem lemma_4_7_complex {Q : Quantizer} (o : CoreOptics) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (lo : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (Y 0) F)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) (he : Escapes A)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hp : ∀ n ∈ A, Sobolev (5/2) R n ∨ C11 M n)
    (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    ComplexFamily A l u Y Z :=
  (lemma_4_7 o c hj p z f t lo speed lap spec hankel hl hu he hM hR hp hk hz).complex

#print axioms UniformAt.complex
#print axioms lemma_4_7_complex
end ComplexUniform

/- Manuscript convention immediately following the definition of Op_h.
Restrict the left kernel to a fixed neighborhood of the diagonal.
This choice contains every pair at distance less than one. On the
output footprint it is exactly the disk of the physical experiment. -/
section LeftQuantization
open Helmholtz.Paper.SmoothRows (phaseFactor left rightRow weighted)
variable {S a b h E : ℝ} {B : CSymbol} {z : Phase} {η : ℝ}
    {D : Operators} {m : Arc.Coeff} {G : Set Arc.Coeff}

def diagonalDomain (S : ℝ) (x : Plane) :=
  Metric.ball (0:Plane) S ∪ Metric.ball x 1

theorem diagonal_open (S : ℝ) :
    IsOpen {p : Plane × Plane | p.2 ∈ diagonalDomain S p.1} :=
  (show IsOpen {p : Plane × Plane | p.2 ∈ Metric.ball (0:Plane) S} from
    Metric.isOpen_ball.preimage continuous_snd).union
      (show IsOpen {p : Plane × Plane | dist p.2 p.1 < 1} from
        isOpen_lt (continuous_snd.dist continuous_fst) continuous_const)

theorem diagonal_near {x y : Plane} (S : ℝ) (hxy : dist x y < 1) :
    y ∈ diagonalDomain S x :=
  Or.inr (Metric.mem_ball.mpr ((dist_comm y x).trans_lt hxy))

theorem diagonal_eq {x : Plane} (hx : ‖x‖+1 ≤ S) :
    diagonalDomain S x = Metric.ball (0:Plane) S := by
  refine Subset.antisymm (union_subset Subset.rfl ?_) subset_union_left
  intro y hy
  have h := dist_triangle y x 0
  rw [dist_zero_right,dist_zero_right] at h
  rw [Metric.mem_ball,dist_zero_right]
  linarith [Metric.mem_ball.mp hy]

def paperLeft (h : ℝ) (B : CSymbol) (x y : Plane) : ℂ :=
  (1 / (((2*Real.pi*h)^2:ℝ):ℂ)) *
    ∫ ξ : Plane, phaseFactor h x y ξ * B x ξ

def paperRow (S h : ℝ) (B : CSymbol) (m : Arc.Coeff) (u : ResolvingRows) : ResolvingRows :=
  fun E x => ∫ y in diagonalDomain S x,
    conj (paperLeft h B x y) • (Real.sqrt (m y) • u (Real.sqrt E/h) y)

theorem fixed_integrable {A : Symbol} (hA : Pure A) (h : ℝ) (x y : Plane) :
    Integrable (fun ξ => phaseFactor h x y ξ * (A x ξ : ℂ)) := by
  have hc : Continuous (fun ξ => A x ξ) :=
    hA.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  apply Continuous.integrable_of_hasCompactSupport
  · unfold phaseFactor
    fun_prop
  apply HasCompactSupport.of_support_subset_isCompact (hA.compact.isCompact.image continuous_snd)
  intro ξ hξ
  refine ⟨(x,ξ),subset_tsupport _ ?_,rfl⟩
  intro hz
  change A x ξ = 0 at hz
  exact hξ (by simp [hz])

theorem paperLeft_parts (hb : CPure B) (h : ℝ) (x y : Plane) :
    paperLeft h B x y =
      left h (fun _ _ => 1) (Function.uncurry (rePart B)) x y +
        Complex.I * left h (fun _ _ => 1) (Function.uncurry (imPart B)) x y := by
  have he : (fun ξ => phaseFactor h x y ξ * B x ξ) = fun ξ =>
      phaseFactor h x y ξ * (rePart B x ξ : ℂ) +
      Complex.I * (phaseFactor h x y ξ * (imPart B x ξ : ℂ)) := by
    funext ξ
    unfold rePart imPart
    calc
      _ = phaseFactor h x y ξ * (((B x ξ).re:ℂ) + ((B x ξ).im:ℂ) * Complex.I) := by
        rw [Complex.re_add_im]
      _ = _ := by ring
  rw [paperLeft,he,integral_add (fixed_integrable hb.rePart h x y)
    ((fixed_integrable hb.imPart h x y).const_mul Complex.I),integral_const_mul]
  simp only [left,Function.uncurry]
  ring

def cFits (S : ℝ) (B : CSymbol) : Prop :=
  CPure B ∧ ∀ p ∈ tsupport (Function.uncurry B), ‖p.1‖+1 ≤ S

theorem cFit (hb : CPure B) (hn : cNear B z η) (hs : η ≤ 1)
    (hz : ‖z.1‖+2 ≤ S) : cFits S B := by
  refine ⟨hb,?_⟩
  intro p hp
  have hd := hn p hp
  rw [Prod.dist_eq,max_le_iff] at hd
  have h := dist_triangle p.1 z.1 0
  rw [dist_zero_right,dist_zero_right] at h
  linarith [hd.1]

set_option maxHeartbeats 550000 in
theorem paperRow_disk (hb : cFits S B) (h E : ℝ) (m : Arc.Coeff)
    (u : ResolvingRows) (x : Plane) :
    paperRow S h B m u E x = ∫ y in Metric.ball (0:Plane) S,
      conj (paperLeft h B x y) • (Real.sqrt (m y) • u (Real.sqrt E/h) y) := by
  unfold paperRow
  by_cases hx : ‖x‖+1 ≤ S
  · rw [diagonal_eq hx]
  have hz (ξ : Plane) : B x ξ = 0 := by
    have ht : (x,ξ) ∉ tsupport (Function.uncurry B) := fun he => hx (hb.2 (x,ξ) he)
    have hz' := image_eq_zero_of_notMem_tsupport ht
    exact hz'
  have hn (y : Plane) : paperLeft h B x y = 0 := by simp [paperLeft,hz]
  have he (y : Plane) :
      conj (paperLeft h B x y) • (Real.sqrt (m y) • u (Real.sqrt E/h) y) = 0 := by
    rw [hn y,map_zero]
    exact zero_smul ℂ _
  simp only [he,integral_zero]

set_option maxHeartbeats 1200000 in
theorem cObserved_eq (hc : PhysicalCuts D G S) (hm : m ∈ G) (w : Weights m)
    (hb : cFits S B) (hh : 0 < h) (hcm : Continuous m) (hu : positiveRows (D.r m))
    (hE : 0 < E) (x : Plane) :
    cObserved w h (D.V m) S B E x = paperRow S h B m (D.r m) E x := by
  have hk := div_pos (Real.sqrt_pos.mpr hE) hh
  have hv : Continuous (D.r m (Real.sqrt E/h)) := continuous_iff_continuousAt.mpr fun y =>
    (hu (y,Real.sqrt E/h) hk).comp (f:=fun z : Plane => (z, Real.sqrt E/h)) (continuousAt_id.prodMk continuousAt_const)
  let r := weighted m (D.r m (Real.sqrt E/h))
  let f := fun A : Symbol => rightRow h (fun _ _ => 1) (Function.uncurry A) r x
  have hi (A : Symbol) (ha : Pure A) :
      IntegrableOn (f A) (Metric.ball (0:Plane) S) :=
    ((column_cont ha hh hcm hv x).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Plane) S)).mono_set Metric.ball_subset_closedBall
  rw [cObserved,trace_identity hc hm w hb.1.rePart hh hcm hu hE x,
    trace_identity hc hm w hb.1.imPart hh hcm hu hE x,paperRow_disk hb]
  change (∫ y in Metric.ball (0:Plane) S, f (rePart B) y) -
      Complex.I • (∫ y in Metric.ball (0:Plane) S, f (imPart B) y) = _
  rw [← integral_smul]
  erw [← integral_sub (hi _ hb.1.rePart)
    (Integrable.smul Complex.I (hi _ hb.1.imPart))]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.smul_apply,paperLeft_parts hb.1,map_add,map_mul,Complex.conj_I,neg_mul,
    ← sub_eq_add_neg,sub_smul,mul_smul,f,Paper.SmoothRows.rightRow,r,weighted]

end LeftQuantization

section ManuscriptKernel
variable {D : Operators} {G U : Set Arc.Coeff} {A : Set Medium} {Y : Radial.Profile}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {m n : Arc.Coeff}
    {S a b h d K k₀ l u J : ℝ} {L : Plane → ℝ} {χ : ℝ → ℝ}
    {B B' : CSymbol} {Q : LongChain.Op} {p q : Medium}

/-- The integral in (product) with C = I. The output is the left
quantization of B with the fixed diagonal restriction. The input
contains the real cutoff multiplied by the square root of m. -/
def paperKernel (D : Operators) (m n : Arc.Coeff) (B B' : CSymbol)
    (χ : ℝ → ℝ) (L : Plane → ℝ) (S h : ℝ) (x y : Plane) : ℂ :=
  (h:ℂ)^2 * ∫ E in Ioi (0:ℝ), (χ E:ℂ)^2 *
    densityPair h (paperRow S h B m (D.r m) E x)
      ((L y * Real.sqrt (m y)) • D.r m (Real.sqrt E/h) y) *
    densityPair h (paperRow S h B' n (D.r n) E x)
      ((L y * Real.sqrt (n y)) • D.r n (Real.sqrt E/h) y)

theorem product_positive (hχ : Energy χ a b) (R T : FieldPair) (h : ℝ) (x y : Plane) :
    productKernel a b h χ R T x y =
      (h:ℂ)^2 * ∫ E in Ioi (0:ℝ), energyFiber h χ R T x y E := by
  let f := energyFiber h χ R T x y
  have hz (E : ℝ) (he : E ∉ tsupport χ) : f E = 0 := by
    simp [f,energyFiber,image_eq_zero_of_notMem_tsupport he]
  change (h:ℂ)^2 * (∫ E in Icc (a^2) (b^2), f E) = (h:ℂ)^2 * ∫ E in Ioi (0:ℝ), f E
  have hu (E : ℝ) (he : E ∉ Icc (a^2) (b^2)) : f E = 0 :=
    hz _ fun hh => he (Ioo_subset_Icc_self (hχ.cover hh))
  have hv (E : ℝ) (he : E ∉ Ioi (0:ℝ)) : f E = 0 :=
    hz _ fun hh => he (hχ.profile.positive hh)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hu,
    setIntegral_eq_integral_of_forall_compl_eq_zero hv]

theorem CNormal.paper (hq : CNormal D m n B B' χ L S a b h Q)
    (P : Physics Y G D S k₀ K d)
    (hm : m ∈ G) (hn : n ∈ G) (he : Eligible d m) (he' : Eligible d n)
    (hh : 0 < h) (hχ : Energy χ a b) (hB : cFits S B) (hB' : cFits S B') :
    kernelAction Q (paperKernel D m n B B' χ L S h) := by
  obtain ⟨w,z,hq⟩ := hq
  have hu := positive_rows P.classical P.lower P.radius P.cuts hm he
  have hv := positive_rows P.classical P.lower P.radius P.cuts hn he'
  apply equal_kernel hq
  intro x y
  rw [product_positive hχ,paperKernel]
  apply congrArg ((h:ℂ)^2 * ·)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E hE
  have hp : 0 < E := hE
  simp only [energyFiber,cObservedPair,inputRows,maskPair,plane_mask_row,
    cObserved_eq P.cuts hm w hB hh he.1.continuous hu hp,
    cObserved_eq P.cuts hn z hB' hh he'.1.continuous hv hp]

/-- The positive square root in (dv) uses the original, unsmoothed
fields. The energy integral is finite for every admissible test. -/
theorem data_window (E : Arc.Experiment A G U μ Y D l u J S K k₀ d)
    (hp : p ∈ A) (hq : q ∈ A) (ha : 0 < a) (hh : 0 < h) (b : ℝ)
    {v : Signal} (hv : PaperTest v) :
    let e := dataError (D.r p.n) (D.r q.n) v
    IntegrableOn (fun k => e k ^ 2) (Icc (a/h) (b/h)) ∧
    0 ≤ Helmholtz.Nontrapping.window e a b h ∧
    Helmholtz.Nontrapping.window e a b h ^ 2 = h * ∫ k in Icc (a/h) (b/h),
      (k^(3/2:ℝ) * ‖fieldData (D.r p.n) (D.r q.n) v k‖)^2 := by
  have hp' : p.n ∈ U := E.include_raw ⟨p,hp,rfl⟩
  have hq' : q.n ∈ U := E.include_raw ⟨q,hq,rfl⟩
  have hu := positive_rows E.physics.classical E.physics.lower E.physics.radius
    E.physics.cuts hp' (E.flight.floor _ hp')
  have ht := positive_rows E.physics.classical E.physics.lower E.physics.radius
    E.physics.cuts hq' (E.flight.floor _ hq')
  exact ⟨data_integrable ha hh (field_continuous hu ht hv.test) b,
    window_nonneg _ _ _ _,window_sq _ _ _ hh⟩
end ManuscriptKernel

section Manuscript
open Helmholtz.Nontrapping.PhysicalPrior (C11)
open Helmholtz.HourD (Escapes limits BesselNormalization CoreOptics)
open Helmholtz.Concentration.Virial (convergesC1)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Paper.Window (HankelProfile)
variable {A : Set Medium} {G U : Set Arc.Coeff} {D : Operators}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {Y : Radial.Profile}
    {l u M R S J K d k₀ a b C h : ℝ} {χ : ℝ → ℝ} {w : Arc.Coeff} {Z : Set Phase}
    {L : Plane → ℝ} {B B' : CSymbol} {p q : Medium}

/-- This form no longer mentions chosen weights, Gram readings,
propagation cutoffs, or corrections to the measured data. -/
def PaperEstimate (D : Operators) (μ : Measure Plane) (p q : Medium)
    (B B' : CSymbol) (χ : ℝ → ℝ) (L : Plane → ℝ) (S a b h C : ℝ) : Prop :=
  let m := smoothAt μ p.n h
  let n := smoothAt μ q.n h
  let T := paperKernel D m n B B' χ L S h
  (∃! Q : LongChain.Op, kernelAction Q T) ∧
  ∀ v : Signal, PaperTest v →
    let e := dataError (D.r p.n) (D.r q.n) v
    IntegrableOn (fun k => e k ^ 2) (Icc (a/h) (b/h)) ∧
    (∃! F : Signal, contrastInput m n F v) ∧
    ∀ F : Signal, contrastInput m n F v →
      ∀ Q : LongChain.Op, kernelAction Q T →
        ‖Q F‖ ≤ C * Real.sqrt h *
          (Real.sqrt (h * ∫ k in Icc (a/h) (b/h), e k ^ 2) + qNorm v)

theorem CConclusion.paper (r : CConclusion D μ (p,q) B B' χ L S a b h C)
    (E : Arc.Experiment A G U μ Y D l u J S K k₀ d)
    (hp : p ∈ A) (hq : q ∈ A) (hm : smoothAt μ p.n h ∈ U) (hn : smoothAt μ q.n h ∈ U)
    (hh : 0 < h) (hχ : Energy χ a b) (hB : cFits S B) (hB' : cFits S B') :
    PaperEstimate D μ p q B B' χ L S a b h C := by
  obtain ⟨T,hT⟩ := r.1
  have hkernel := hT.paper E.physics hm hn (E.flight.floor _ hm) (E.flight.floor _ hn)
    hh hχ hB hB'
  refine ⟨⟨T,hkernel,fun _ h => kernel_unique h hkernel⟩,?_⟩
  intro v hv
  obtain ⟨⟨F,hF⟩,hb⟩ := r.2 v hv
  refine ⟨(data_window E hp hq hχ.pos hh b hv).1,⟨F,hF,?_⟩,?_⟩
  · intro F' hF'
    apply Lp.ext
    filter_upwards [hF',hF] with x hx hy
    exact hx.trans hy.symm
  intro W hw Q hQ
  rw [kernel_unique hQ hkernel]
  exact hb W hw T hT

def PaperAt (D : Operators) (μ : Measure Plane) (A : Set Medium) (w : Arc.Coeff)
    (Z : Set Phase) (χ : ℝ → ℝ) (S a b : ℝ) : Prop :=
  ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
    ∀ z ∈ Z, ∀ B B' : CSymbol, CPure B → CPure B' → cNear B z η → cNear B' z η →
      ∀ L : Plane → ℝ, Continuous L → HasCompactSupport L →
        (∀ x, ‖x‖ ≤ 5/4 → L x = 1) →
        ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
          ∀ h : ℝ, 0 < h → h < h₀ →
            ∀ p q : Medium, p ∈ A → q ∈ A → C1Close p.n w ε → C1Close q.n w ε →
              PaperEstimate D μ p q B B' χ L S a b h C

theorem CUniformAt.paper (r : CUniformAt D μ A w Z χ S a b)
    (E : Arc.Experiment A G U μ Y D l u J S K k₀ d)
    (hz : ∀ z ∈ Z, ‖z.1‖+2 ≤ S) (hχ : Energy χ a b) :
    PaperAt D μ A w Z χ S a b := by
  obtain ⟨ε,η,he,hs,hf⟩ := r
  obtain ⟨δ,hd,hmember⟩ := E.flight.member
  refine ⟨ε,min η 1,he,lt_min hs zero_lt_one,?_⟩
  intro z hz' B B' hB hB' hn hn' L hL hK hL'
  have hf₁ := cFit hB hn (min_le_right _ _) (hz z hz')
  have hf₂ := cFit hB' hn' (min_le_right _ _) (hz z hz')
  obtain ⟨C,t,hc,ht,hbound⟩ := hf z hz' B B' hB hB'
    (fun x hx => (hn x hx).trans (min_le_left _ _))
    (fun x hx => (hn' x hx).trans (min_le_left _ _)) L hL hK hL'
  refine ⟨C,min t δ,hc,lt_min ht hd,?_⟩
  intro h hh hsmall p q hp hq hp' hq'
  obtain ⟨ht',hd'⟩ := lt_min_iff.mp hsmall
  exact (hbound h hh ht' p q hp hq hp' hq').paper E hp hq
    (hmember _ ⟨p,hp,rfl⟩ h ⟨hh,hd'.le⟩)
    (hmember _ ⟨q,hq,rfl⟩ h ⟨hh,hd'.le⟩) hh hχ hf₁ hf₂

def PaperFamily (A : Set Medium) (l u : ℝ) (Y : Radial.Profile) (Z : Set Phase) : Prop :=
  ∃ (S : ℝ) (U : Set Arc.Coeff) (D : Operators) (V J K : ℝ),
    5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
    Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2) ∧
    ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
      (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
      ∀ (a b : ℝ) (χ : ℝ → ℝ), Energy χ a b →
        PaperAt D Arc.stencilLaw A w Z χ S a b

theorem ComplexFamily.paper (r : ComplexFamily A l u Y Z) : PaperFamily A l u Y Z := by
  obtain ⟨S,U,D,V,J,K,hs,hZ,E,hf⟩ := r
  refine ⟨S,U,D,V,J,K,hs,hZ,E,?_⟩
  intro w hd hc a b χ hχ
  exact (hf w hd hc a b χ hχ).2.paper E hZ hχ

/-- Direct reading of Lemma 4.7 with the left-quantized kernel and
the positive-energy integral of (product), for every admissible v. -/
theorem lemma_4_7_paper {Q : Quantizer} (o : CoreOptics) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (lo : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (Y 0) F)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) (he : Escapes A)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hp : ∀ n ∈ A, Sobolev (5/2) R n ∨ C11 M n)
    (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    PaperFamily A l u Y Z :=
  (lemma_4_7_complex o c hj p z f t lo speed lap spec hankel hl hu he hM hR hp hk hz).paper

#print axioms cObserved_eq
#print axioms CNormal.paper
#print axioms lemma_4_7_paper
end Manuscript

section CutoffChoices
open Helmholtz.HourD (limits)
open Helmholtz.Concentration.Virial (convergesC1)
open Metric
variable {A : Set Medium} {D : Operators} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {l u S a b η : ℝ} {χ : ℝ → ℝ} {w : Arc.Coeff} {Z : Set Phase}

/-- A nonzero choice in every allowed phase cell. This also works
when the center of the cell lies outside the support of both media. -/
theorem unit_symbol (z : Phase) (hr : 0 < η) :
    ∃ B : CSymbol, CPure B ∧ cNear B z η ∧
      ∀ p ∈ ball z (η/2), B p.1 p.2 = 1 := by
  let x : ContDiffBump z.1 := ⟨η/2,η,half_pos hr,half_lt_self hr⟩
  let y : ContDiffBump z.2 := ⟨η/2,η,half_pos hr,half_lt_self hr⟩
  let B : CSymbol := fun p q => ((x p * y q : ℝ) : ℂ)
  have hc : ContDiff ℝ ∞ (Function.uncurry B) := Complex.ofRealCLM.contDiff.comp
    ((x.contDiff.comp contDiff_fst).mul (y.contDiff.comp contDiff_snd))
  have hs : tsupport (Function.uncurry B) ⊆ closedBall z η := by
    apply closure_minimal _ isClosed_closedBall
    intro p hp
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    constructor
    · exact le_of_not_gt fun h => hp (by simp [Function.uncurry,B,x.zero_of_le_dist h.le])
    · exact le_of_not_gt fun h => hp (by simp [Function.uncurry,B,y.zero_of_le_dist h.le])
  refine ⟨B,⟨hc,(isCompact_closedBall z η).of_isClosed_subset isClosed_closure hs⟩,
    fun p hp => mem_closedBall.mp (hs hp),?_⟩
  intro p hp
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp
  have h₁ := x.one_of_mem_closedBall (mem_closedBall.mpr hp.1.le)
  have h₂ := y.one_of_mem_closedBall (mem_closedBall.mpr hp.2.le)
  simp [B,h₁,h₂]

theorem input_cutoff :
    ∃ L : Plane → ℝ, ContDiff ℝ ∞ L ∧ HasCompactSupport L ∧
      tsupport L ⊆ ball (0:Plane) (3/2) ∧ ∀ x, ‖x‖ ≤ 4/3 → L x = 1 := by
  let f : ContDiffBump (0:Plane) := ⟨4/3,17/12,by norm_num,by norm_num⟩
  refine ⟨f,f.contDiff,f.hasCompactSupport,?_,?_⟩
  · intro x hx
    rw [f.tsupport_eq,mem_closedBall] at hx
    exact mem_ball.mpr (hx.trans_lt (by norm_num [f]))
  intro x hx
  exact f.one_of_mem_closedBall (mem_closedBall.mpr (by rwa [dist_zero_right]))

/-- Exhibit simultaneous cutoffs satisfying the manuscript support
requirements at every point, with the same two neighborhood radii. -/
theorem PaperAt.samples (r : PaperAt D μ A w Z χ S a b) :
    ∃ (ε η : ℝ) (L : Plane → ℝ), 0 < ε ∧ 0 < η ∧ ContDiff ℝ ∞ L ∧
      HasCompactSupport L ∧ tsupport L ⊆ ball (0:Plane) (3/2) ∧
      (∀ x, ‖x‖ ≤ 4/3 → L x = 1) ∧
      ∀ z ∈ Z, ∃ B : CSymbol, CPure B ∧ cNear B z η ∧
        (∀ p ∈ ball z (η/2), B p.1 p.2 = 1) ∧
        ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
          ∀ p q : Medium, p ∈ A → q ∈ A → C1Close p.n w ε → C1Close q.n w ε →
            PaperEstimate D μ p q B B χ L S a b h C := by
  obtain ⟨ε,η,he,hs,hf⟩ := r
  obtain ⟨L,hL,hk,hb,hl⟩ := input_cutoff
  refine ⟨ε,η,L,he,hs,hL,hk,hb,hl,?_⟩
  intro z hz
  obtain ⟨B,hB,hn,hu⟩ := unit_symbol z hs
  exact ⟨B,hB,hn,hu,hf z hz B B hB hB hn hn L hL.continuous hk
    (fun x hx => hl x (hx.trans (by norm_num)))⟩

/-- If only a compact positive-energy profile is specified, choose
one band before the reference medium or either output symbol. -/
theorem PaperFamily.for_profile (r : PaperFamily A l u Y Z) (hc : Profile χ) :
    ∃ (a b S : ℝ) (U : Set Arc.Coeff) (D : Operators) (V J K : ℝ),
      0 < a ∧ a < b ∧ Energy χ a b ∧ 5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
      Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2) ∧
      ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
        (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
        PaperAt D Arc.stencilLaw A w Z χ S a b := by
  obtain ⟨_,a,b,ha,hb,hχ,_,_⟩ := Early.energy_band hc
  obtain ⟨S,U,D,V,J,K,hs,hZ,E,hf⟩ := r
  exact ⟨a,b,S,U,D,V,J,K,ha,hb,hχ,hs,hZ,E,fun w hd ht => hf w hd ht a b χ hχ⟩

#print axioms PaperAt.samples
#print axioms PaperFamily.for_profile
end CutoffChoices

end Helmholtz.Nontrapping.ShellGain.Measured
end
