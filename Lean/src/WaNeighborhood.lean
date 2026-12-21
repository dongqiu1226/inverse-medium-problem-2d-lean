import WaCommonCost

/-! Lemma 2.2. From the original Lemma 2.1 certificate obtain a whole
neighborhood with a fixed multiplier, observation radius and cost. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)

def Eligible (a : ℝ) (m : Coef) :=
  ContDiff ℝ 1 m ∧ (∀ x, a ≤ m x) ∧ flatOutside m (3/2)

def LocalThree (m : Coef) := ∃ (f : Coef) (ε c : ℝ),
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ 0 < ε ∧ 0 < c ∧
  ∀ n : Coef, NearBall m n 3 ε → ConvexBall n f 3 c

theorem local_three {m : Coef} (hp : LocalPotential m) : LocalThree m :=
  hp 3 (by norm_num)

theorem near_transitive {m n p : Coef} {ε : ℝ}
    (h : NearBall m n 3 (ε/2)) (g : NearBall n p 3 (ε/2)) :
    NearBall m p 3 ε := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := h x hx
  obtain ⟨g₁,g₂⟩ := g x hx
  constructor
  · have ht := abs_add_le (p x - n x) (n x - m x)
    rw [sub_add_sub_cancel] at ht
    linarith
  · have ht := norm_add_le (fderiv ℝ p x-fderiv ℝ n x) (fderiv ℝ n x-fderiv ℝ m x)
    rw [sub_add_sub_cancel] at ht
    linarith

theorem local_three_near {m : Coef} (hp : LocalThree m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : Coef, NearBall m n 3 δ → LocalThree n := by
  obtain ⟨f,ε,c,hf,hs,hε,hc,h⟩ := hp
  refine ⟨ε/2,by positivity,?_⟩
  intro n hn
  exact ⟨f,ε/2,c,hf,hs,by positivity,hc,fun p hp ↦ h p (near_transitive hn hp)⟩

theorem multiplier_near {m : Coef} {a : ℝ} (ha : 0 < a)
    (hm : ContDiff ℝ 1 m) (hp : LocalThree m) (S : ℝ) :
    ∃ ε c R L M : ℝ, ∃ f γ : Coef,
      0 < ε ∧ 0 < c ∧ S < R ∧ 0 ≤ M ∧
      ∀ n : Coef, Eligible a n → NearBall m n 3 ε → Multiplier n f γ a c R L M := by
  obtain ⟨f,ε,c,hf,hc,hε,hc',hlocal⟩ := hp
  obtain ⟨b,hb,hs,hz⟩ := collar_radius hc S
  obtain ⟨H,hH,hh⟩ := bounded_hessian hf b
  let L := c+H
  let R := b+1
  let g := reinforce f L
  let γ := floorField b c L
  have hg : ContDiff ℝ ∞ g := reinforce_smooth hf L
  have hγ : ContDiff ℝ ∞ γ := floor_smooth b c L
  obtain ⟨B,hB,hprofile⟩ := profile_bound hg hγ R
  obtain ⟨N,hN,hder⟩ := derivative_near hm hε
  have hL : c ≤ L := le_add_of_nonneg_right hH
  have hM := (budget_nonneg ha hB hN).trans (le_max_right (2*L*R) _)
  refine ⟨ε,c,R,L,max (2*L*R) (budget a B N),g,γ,hε,hc',by unfold R; linarith,hM,?_⟩
  rintro n ⟨hn,hn',hn''⟩ hnear
  exact ⟨ha,hc',hc'.le.trans hL,hM,hn',fun x ↦ (floor_bounds hL b x).1,hg,
    weight_smooth hg hγ hn (fun x ↦ ha.trans_le (hn' x)),
    radial_weight hb hf hz hn'' c L,global_floor hf hn'' hb hz hc' (hlocal n hnear) hH hh,
    profile_cost hg hγ hn ha hn' (hder n hn'' hnear) hB hN hprofile L⟩

theorem local_high_frequency (hG : ClassicalGreen)
    {m : Coef} {a : ℝ} (ha : 0 < a) (hm : ContDiff ℝ 1 m)
    (hp : LocalThree m) (S : ℝ) :
    ∃ ε K C R : ℝ, 0 < ε ∧ 0 < K ∧ 0 ≤ C ∧ S < R ∧
      ∀ n : Coef, Eligible a n → NearBall m n 3 ε →
      ∀ k : ℝ, K ≤ k → ∀ u F : Field, OutgoingDisk n u F k S →
        k*diskNorm R u ≤ C*diskNorm R F := by
  obtain ⟨ε,c,R,L,M,f,γ,hε,hc,hr,hM,h⟩ := multiplier_near ha hm hp S
  have hd := positive_floor ha hc
  exact ⟨ε,threshold (coercive a c) M,resolventFactor (coercive a c) M,R,
    hε,threshold_pos _ _,div_nonneg (mul_nonneg (by norm_num) hM) hd.le,hr,
    fun n hn he k hk u F hu ↦ high_disk hG hu hr (h n hn he) hk⟩

#print axioms local_three
#print axioms near_transitive
#print axioms local_three_near
#print axioms multiplier_near
#print axioms local_high_frequency
end Helmholtz.WaveWindow.Control
end
