import NextA2Controls
import ScOutputCover
import HourGramFields

/-! Incoming rays for the diagonal branch. First fix the compact
set of half-momenta and a positive energy window, then choose the
support radius as small as both propagation arguments require. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set Filter Metric EqualEnergy Helmholtz.P1S4Regular Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual (near Pure)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (OutputPair output_bump sampledEnergy footprint plateau)
open scoped Topology ContDiff

variable {l u s : ℝ} {m n : Plane → ℝ} {N : ℕ} {B : Fin N → Symbol} {χ : ℝ → ℝ}

def seed (p : Plane × Plane) := (p.1,midpoint p.2)
def seedSet := seed '' shellRegion target

theorem seed_compact : IsCompact seedSet :=
  (shell_compact target_compact).image
    (show Continuous seed by unfold seed EqualEnergy.midpoint; fun_prop)

theorem seed_bounds (z : Plane × Plane) (hz : z ∈ seedSet) :
    ‖z.1‖ ≤ 3/2 ∧ ‖z.2‖ ∈ Icc (1/4:ℝ) 2 := by
  obtain ⟨p,hp,rfl⟩ := hz
  obtain ⟨ha,hb⟩ := shell_band shell_ok p hp
  have hx : p.1 ∈ closedBall (0:Plane) (3/2) := hp.1
  rw [mem_closedBall,dist_zero_right] at hx
  refine ⟨hx,?_⟩
  change ‖(1/2:ℝ) • p.2‖ ∈ Icc (1/4:ℝ) 2
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact ⟨by linarith,by linarith⟩

theorem seed_spatial (z : Plane × Plane) (hz : z ∈ seedSet) : ‖z.1‖ ≤ 2 :=
  (seed_bounds z hz).1.trans (by norm_num)

theorem seed_band (hl : 0 < l) {a : ℝ} (ha : a ∈ Icc l u)
    {z : Plane × Plane} (hz : z ∈ seedSet) :
    ‖z.2‖^2/a ∈ Icc ((1/4:ℝ)^2/u) (4/l) := by
  have hp := hl.trans_le ha.1
  have h := (seed_bounds z hz).2
  constructor
  · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h.1 2) hp ha.2
  exact div_le_div₀ (by norm_num) (by nlinarith [norm_nonneg z.2,h.2]) hl ha.1

theorem seed_energy (hl : 0 < l) (hm : ∀ x, m x ∈ Icc l u)
    (z : Plane × Plane) (hz : z ∈ seedSet) :
    (1/4:ℝ)^2/u ≤ sampledEnergy m z := (seed_band hl (hm z.1) hz).1

structure BandLight (χ : ℝ → ℝ) (l u : ℝ) : Prop where
  profile : Profile χ
  nn : ∀ t, 0 ≤ χ t
  small : ∀ t, χ t ≤ 1
  light : Lights χ (shellRegion target) l u

theorem band_light (hl : 0 < l) (hu : l ≤ u) : ∃ χ, BandLight χ l u := by
  have hp := hl.trans_le hu
  have hi : (1/4:ℝ)^2/u ≤ 4/l := div_le_div₀ (by norm_num) (by norm_num) hl hu
  obtain ⟨χ,hχ⟩ := range_cut (by positivity) hi
  refine ⟨χ,⟨hχ.smooth,hχ.compact,fun t ht => hχ.pos t ht⟩,hχ.nn,hχ.le_one,?_⟩
  intro p hp a ha
  have hz : seed p ∈ seedSet := ⟨p,hp,rfl⟩
  exact zero_lt_one.trans_eq (hχ.one _ (seed_band hl ha hz)).symm

structure Incoming (B : Fin N → Symbol) (s : ℝ) : Prop where
  pure : ∀ j, Pure (B j)
  nn : ∀ j x ξ, 0 ≤ B j x ξ
  close : ∀ j, ∃ z ∈ seedSet, near (B j) z s
  inside : ∀ j x, x ∈ footprint (B j) → ‖x‖ ≤ 13/8
  covers : Meets B B (shellRegion target)
  cuts : ∀ {χ : ℝ → ℝ}, Profile χ → ∀ j, Cutoffs (B j) (B j) χ (1/8) 4 1

theorem incoming (hs : 0 < s) : ∃ (N : ℕ) (B : Fin N → Symbol), Incoming B s := by
  classical
  let d := min s (1/16)
  have hd : 0 < d := by unfold d; positivity
  have hs' : d ≤ s := min_le_left _ _
  have hd' : d ≤ 1/16 := min_le_right _ _
  let U := fun z : seedSet => ball z.val (d/2)
  have hcov : seedSet ⊆ ⋃ z, U z :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos hd)⟩
  obtain ⟨J,hJ⟩ := seed_compact.elim_finite_subcover U (fun _ => isOpen_ball) hcov
  let N := Fintype.card ↥J
  let e : Fin N ≃ ↥J := (Fintype.equivFin ↥J).symm
  let z := fun j => (e j).val.val
  have hz (j : Fin N) : z j ∈ seedSet := (e j).val.property
  have hex (j : Fin N) := output_bump (seed_bounds _ (hz j)).1
    (seed_bounds _ (hz j)).2 hd hd'
  choose b h₁ h₂ using hex
  let B : Fin N → Symbol := fun j x ξ => b j (x,ξ)
  have pure (j : Fin N) : Pure (B j) := ⟨(h₁ j).smooth,(h₁ j).compact⟩
  refine ⟨N,B,pure,fun j x ξ => ((h₁ j).range (x,ξ)).1,?_,?_,?_,?_⟩
  · intro j
    exact ⟨z j,hz j,fun w hw => (mem_closedBall.mp ((h₁ j).support hw)).trans hs'⟩
  · intro j x hx
    obtain ⟨w,hw,rfl⟩ := hx
    have h := mem_closedBall.mp ((h₁ j).support hw)
    rw [Prod.dist_eq,max_le_iff] at h
    change ‖w.1‖ ≤ 13/8
    have hdist := dist_triangle w.1 (z j).1 0
    rw [dist_zero_right,dist_zero_right] at hdist
    linarith [h.1,(seed_bounds _ (hz j)).1]
  · intro p hp
    have hw : seed p ∈ seedSet := ⟨p,hp,rfl⟩
    obtain ⟨u,hu⟩ := mem_iUnion.mp (hJ hw)
    obtain ⟨hu',hpu⟩ := mem_iUnion.mp hu
    let i := e.symm ⟨u,hu'⟩
    have hmem : seed p ∈ ball (z i) (d/2) := by
      simpa only [i,z,U,Equiv.apply_symm_apply] using hpu
    have hpos := zero_lt_one.trans_eq (h₂ i _ hmem).symm
    exact ⟨i,hpos,hpos⟩
  intro χ hχ j
  refine ⟨by norm_num,by norm_num,by norm_num,(pure j).smooth,(pure j).smooth,hχ.smooth,
    (pure j).compact,(pure j).compact,hχ.compact,?_⟩
  intro x ξ η hx hy
  have hp := (h₁ j).angle x ξ η (subset_tsupport _ hx) (subset_tsupport _ hy)
  exact ⟨hp.1.1,hp.1.2,hp.2.1.1,hp.2.2⟩

theorem Incoming.windows (h : Incoming B s) (hχ : Profile χ) : Windows B B χ :=
  fun j => ⟨_,_,_,h.cuts hχ j⟩

theorem Incoming.ellipticity {θ : Plane → ℝ} (h : Incoming B s)
    (hθ : plateau θ (4/3) (3/2)) (hl : 0 < l) (hu : l ≤ u)
    (hχ : BandLight χ l u) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ {m n : Plane → ℝ}, Values m n l u →
      (∀ x, |m x-n x| ≤ δ) →
      PositiveOnShell (massSymbol m n B B χ) (inputWeight m n) (castReal θ) target c := by
  obtain ⟨δ,c,hd,hc,he⟩ := annular_ellipticity (θ:=castReal θ) shell_ok
    (fun x hx => by simp [castReal,hθ.2.2.2.2 x hx]) hl hu h.nn h.nn hχ.nn
    (fun j => (h.pure j).smooth.continuous) (fun j => (h.pure j).smooth.continuous)
    hχ.profile.smooth.continuous h.covers hχ.light
  exact ⟨δ,c,hd,hc,fun {m n} hv hmn => he m n
    (fun j => principal_regular hl (h.cuts hχ.profile j) hv)
    (fun x => ⟨hv.left x,hv.right x,hmn x⟩)⟩

end Helmholtz.Nontrapping.ShellGain.Arc
end
