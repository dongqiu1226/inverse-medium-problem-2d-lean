import FiveB10

/- The coefficient-level modulus in main.tex 241-273. The test uses every
   physical representative of a raw coefficient. Boundedness and nonemptiness
   are proved separately so the convention for sSup outside its domain
   cannot make either estimate vacuous. -/
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit.Coefficients
open Set MeasureTheory Filter
open scoped ENNReal
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts forward_continuous)
open Helmholtz.Simple.Diff.Regularization (regular_inclusion)
set_option maxHeartbeats 3600000

def distance (p : ℝ≥0∞) (n m : Plane → ℝ) : ℝ :=
  (eLpNorm (fun x => n x - m x) p volume).toReal

theorem distance_two (a b : Medium) :
    distance 2 a.n b.n = energyError a b := by
  have e : (fun x => a.n x - b.n x) =ᵐ[volume] ⇑(a.l2 - b.l2) := by
    filter_upwards [a.l2_ae,b.l2_ae,Lp.coeFn_sub a.l2 b.l2] with x hx hy hz
    rw [hz,Pi.sub_apply,hx,hy]
    ring
  rw [distance,energyError,Lp.norm_def,eLpNorm_congr_ae e]

theorem distance_top (a b : Medium) :
    distance ∞ a.n b.n = uniformError a b := by
  have e : (fun x => a.n x - b.n x) =ᵐ[volume] ⇑(a.linf - b.linf) := by
    filter_upwards [a.linf_ae,b.linf_ae,Lp.coeFn_sub a.linf b.linf] with x hx hy hz
    rw [hz,Pi.sub_apply,hx,hy]
    ring
  rw [distance,uniformError,Lp.norm_def,eLpNorm_congr_ae e]

variable {j : ℕ} {β ε K δ D : ℝ} {G : Forward} {I : Set ℝ}

def feasible (j : ℕ) (β ε : ℝ) (p : ℝ≥0∞) (test : Medium → Medium → Prop) : Set ℝ :=
  {r | ∃ n ∈ paperBall j β ε, ∃ m ∈ paperBall j β ε,
    (∀ a b : Medium, a.n = n → b.n = m → test a b) ∧ distance p n m = r}

theorem feasible_eq {p : ℝ≥0∞} {J : Medium → Medium → ℝ}
    (he : ε < 1) (hJ : ∀ a b : Medium, distance p a.n b.n = J a b)
    (test : Medium → Medium → Prop) :
    feasible j β ε p test = errors (smallClass j β ε) J test := by
  ext r
  constructor
  · rintro ⟨n,hn,m,hm,t,e⟩
    obtain ⟨a,ha,rfl⟩ := paper_realized he hn
    obtain ⟨b,hb,rfl⟩ := paper_realized he hm
    exact ⟨a,ha,b,hb,t a b rfl rfl,(hJ a b).symm.trans e⟩
  · rintro ⟨a,ha,b,hb,t,rfl⟩
    refine ⟨a.n,paper_of_small ha,b.n,paper_of_small hb,?_,hJ a b⟩
    intro u v hu hv
    rw [Helmholtz.P1S5Prior.medium_eq hu,Helmholtz.P1S5Prior.medium_eq hv]
    exact t

def bracket (E : Set ℝ) (l u : ℝ) : Prop :=
  E.Nonempty ∧ BddAbove E ∧ l ≤ sSup E ∧ sSup E ≤ u

def bounds (j : ℕ) (β ε : ℝ) (p : ℝ≥0∞) (G : Forward)
    (K δ D L U L' U' : ℝ) : Prop :=
  let E := fun I => feasible j β ε p (onSet G I δ)
  bracket (E (Data.band K)) L U ∧
  bracket (feasible j β ε p (onMean G K δ)) L U ∧
  (Real.exp (-(D*K)) ≤ δ → ∀ I : Set ℝ, I.Nonempty → I ⊆ Data.band K →
    bracket (E I) L' U')

theorem to_bounds {p : ℝ≥0∞} {J : Medium → Medium → ℝ} {B L U L' U' : ℝ}
    (he : ε < 1) (hk : 0 < K) (hd : 0 ≤ δ)
    (hs : (smallClass j β ε).Nonempty)
    (hJ : ∀ a b : Medium, distance p a.n b.n = J a b)
    (bound : ∀ a ∈ smallClass j β ε, ∀ b ∈ smallClass j β ε, J a b ≤ B)
    (cont : ∀ a ∈ smallClass j β ε, ∀ b ∈ smallClass j β ε,
      ContinuousOn (mismatch G a b) (Data.band K))
    (h : TwoSided (smallClass j β ε) G J K δ D L U L' U') :
    bounds j β ε p G K δ D L U L' U' := by
  let S := smallClass j β ε
  obtain ⟨x,hx⟩ := hs
  have valid (T : Medium → Medium → Prop) (ht : T x x) (l u : ℝ)
      (hl : l ≤ modulus S J T) (hu : modulus S J T ≤ u) :
      bracket (feasible j β ε p T) l u := by
    rw [feasible_eq he hJ]
    refine ⟨⟨J x x,x,hx,x,hx,ht,rfl⟩,⟨B,?_⟩,hl,hu⟩
    rintro _ ⟨a,ha,b,hb,_,rfl⟩
    exact bound a ha b hb
  have interval (I : Set ℝ) (ne : I.Nonempty) (sub : I ⊆ Data.band K) (l u : ℝ)
      (hl : l ≤ modulus S J (fun a b => maximum (mismatch G a b) I ≤ δ))
      (hu : modulus S J (fun a b => maximum (mismatch G a b) I ≤ δ) ≤ u) :
      bracket (feasible j β ε p (onSet G I δ)) l u := by
    have eq : modulus S J (onSet G I δ) =
        modulus S J (fun a b => maximum (mismatch G a b) I ≤ δ) := by
      unfold modulus
      apply congrArg sSup
      ext r
      have iff (a : Medium) (ha : a ∈ S) (b : Medium) (hb : b ∈ S) :
          maximum (mismatch G a b) I ≤ δ ↔ onSet G I δ a b := by
        apply max_le_iff ne
        exact (isCompact_Icc.image_of_continuousOn (cont a ha b hb)).bddAbove.mono
          (Set.image_mono sub)
      constructor
      · rintro ⟨a,ha,b,hb,t,e⟩
        exact ⟨a,ha,b,hb,(iff a ha b hb).mpr t,e⟩
      · rintro ⟨a,ha,b,hb,t,e⟩
        exact ⟨a,ha,b,hb,(iff a ha b hb).mp t,e⟩
    apply valid _ _ l u (eq.symm ▸ hl) (eq.symm ▸ hu)
    intro k _
    simpa [mismatch] using hd
  obtain ⟨lo,up,ml,mu,sub⟩ := h
  refine ⟨interval _ (nonempty_Icc.mpr (by linarith : K/2 ≤ K)) Subset.rfl L U lo up,
    valid _ ?_ L U ml mu,?_⟩
  · simpa [onMean,mean,mismatch] using hd
  · intro hD I ne inc
    exact interval I ne inc L' U' (sub hD I ne inc).1 (sub hD I ne inc).2

theorem physical_moduli {F : Forward} {H : Radial.Profile}
    (c : ClassicalFacts H) (prior : PhysicalSharp F) :
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (α r : ℝ), 0 < α → α ≤ 1 →
      5 ≤ (l:ℝ)+α → 0 < r → r ≤ η →
      ∀ D d : ℝ, 0 < D → 0 < d →
      let m := (l:ℝ)+α
      ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      ∀ G : Forward, ForwardProblem (smallClass l α r) G →
        bounds l α r 2 G K δ D
          (a*psi2 m K δ (effectiveRadius K δ)) (C*psi2 m K δ (effectiveRadius K δ))
          (a*psi2 m K δ K) (C*psi2 m K δ K) ∧
        bounds l α r ∞ G K δ D
          (a*psiInf m K δ (effectiveRadius K δ)) (C*psiInf m K δ (effectiveRadius K δ))
          (a*psiInf m K δ K) (C*psiInf m K δ K) := by
  obtain ⟨η,hη,half,prior'⟩ := prior
  refine ⟨η,hη,?_⟩
  intro l α r ha hv hm hr hr' D d hD hd
  have hsmall : r < 1 := by linarith
  obtain ⟨_,_,_,_,_,rates⟩ := prior' l α r ha hv hm hr hr'
  obtain ⟨a,C,ha',hC,est⟩ := (rates D d hD hd).1
  obtain ⟨x,hx,_⟩ := smallClass_distinct hm ha hv hr
  have ne : (smallClass l α r).Nonempty := ⟨x,hx⟩
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ l)
  have reg := regular_inclusion hl (show smallClass l α r ⊆ regular l α r from small_regular)
  refine ⟨a,C,ha',hC,?_⟩
  filter_upwards [est,eventually_gt_atTop (0:ℝ)] with K hest hk
  intro δ hδ hδ' G hg
  have pos : Data.band K ⊆ Ioi (0:ℝ) := fun _ ht => (half_pos hk).trans_le ht.1
  have cont (u : Medium) (hu : u ∈ smallClass l α r) (v : Medium) (hvv : v ∈ smallClass l α r) :
      ContinuousOn (mismatch G u v) (Data.band K) :=
    ((forward_continuous c hg hu (reg hu)).sub (forward_continuous c hg hvv (reg hvv))).norm.mono pos
  obtain ⟨e,t⟩ := hest δ hδ hδ' G hg
  exact ⟨to_bounds hsmall hk hδ.le ne distance_two (fun _ hu _ hw => small_energy_bound hu hw) cont e,
    to_bounds hsmall hk hδ.le ne distance_top (fun _ hu _ hw => small_uniform_bound hu hw) cont t⟩

#print axioms physical_moduli
end Helmholtz.Simple.Diff.LowerAudit.Coefficients
end
