import NextA3Window

/-! The witness lives in the true support. We use the common footprint
once, to put the two endpoints in the same spatial cell, and again to
transfer ordering to every nonzero value of the kernel. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


open Helmholtz.P1S4Actual (near Pure)
open Helmholtz.ShortSymbol (Symbol)
variable {m n n' f : Fn} {Z : Set Phase} {ρ τ T d γ s : ℝ}
  {b b' e e' : Symbol} {z p q : Phase}

theorem footprint_dist (hb : near b z s) {x} (hx : x ∈ footprint b) :
    dist x z.1 ≤ s := by
  obtain ⟨u,hu,rfl⟩ := hx
  have h := hb u hu
  rw [Prod.dist_eq] at h
  exact le_of_max_le_left h

theorem cell_diam (hb : near b z s) {x y} (hx : x ∈ footprint b) (hy : y ∈ footprint b) :
    dist x y ≤ 2*s := by
  refine (dist_triangle x z.1 y).trans ?_
  rw [dist_comm z.1 y]
  linarith [footprint_dist hb hx,footprint_dist hb hy]

/-- Independent of h, of the trajectories and of the coefficient pair.
This is the fixed selection used for the finite spatial sum. -/
structure Active (f : Fn) (d γ : ℝ) (b e e' : Symbol) : Prop where
  rises : ∀ x ∈ footprint b, ∀ y ∈ footprint e, f x + 2*γ ≤ f y
  witnesses : ∃ L ∈ tsupport (Function.uncurry e), ∃ R ∈ tsupport (Function.uncurry e'),
    ‖L.2‖ ∈ Icc (lower d) d⁻¹ ∧ ‖R.2‖ ∈ Icc (lower d) d⁻¹ ∧
    d ≤ ‖L.2 + R.2‖ ∧ d ≤ angularDistance L.2 R.2

theorem Window.active (H : Window m f Z ρ τ T d γ s) (hz : z ∈ Z) (hz' : ‖z.1‖ ≤ ρ)
    (hb : near b z s) (hb' : near b' z s) (he : near e p s) (he' : near e' q s)
    (hbx : ∀ x ∈ footprint b, ‖x‖ ≤ ρ)
    (hny : ∀ y ∈ footprint e, ‖y‖ ≤ ρ) (hny' : ∀ y ∈ footprint e', ‖y‖ ≤ ρ)
    (ha : C1Close n m d) (ha' : C1Close n' m d)
    (hd : ContDiff ℝ 1 n) (hd' : ContDiff ℝ 1 n')
    (h : Keeps n n' (2*s) τ T b b' e e') : Active f d γ b e e' := by
  obtain ⟨⟨y,hy,hy'⟩,t,ht,ht',⟨u,hu,a,hA,L,hL,hi,hj⟩,v,hv,a',hA',R,hR,hi',hj'⟩ := h
  have hs := H.small
  have hsize := H.size
  have h1 : dist (u 0) z ≤ d := (dist_triangle _ a z).trans (by linarith [hb a hA])
  have h2 : dist (v 0) z ≤ d := (dist_triangle _ a' z).trans (by linarith [hb' a' hA'])
  have h3 : paired m d z t L R :=
    ⟨n,n',u,v,ha,ha',hd,hd',hu,hv,h1,h2,by rw [dist_comm]; linarith,
      by rw [dist_comm]; linarith⟩
  have hl : L.1 ∈ footprint e := ⟨L,hL,rfl⟩
  have hr : R.1 ∈ footprint e' := ⟨R,hR,rfl⟩
  have hdLR : dist L.1 R.1 < d := (dist_triangle _ y _).trans_lt
    (by linarith [cell_diam he hl hy,cell_diam he' hy' hr])
  obtain ⟨h4,_,h6,h7,h8,h9⟩ := H.test z hz t ht ht' L R h3 hdLR (hny' _ hr)
  obtain ⟨hL',hR'⟩ := lower_pair H.radius h8 h9 h7
  refine ⟨?_,L,hL,R,hR,⟨hL',h8⟩,⟨hR',h9⟩,h6,h7⟩
  intro x hx y₁ hy₁
  have hx' := H.variation x z.1 (hbx x hx) hz' (by linarith [footprint_dist hb hx])
  have hy₁' := H.variation L.1 y₁ (hny _ hl) (hny _ hy₁) (cell_diam he hl hy₁)
  linarith [(abs_lt.mp hx').2,(abs_lt.mp hy₁').2]

theorem Active.centers (A : Active f d γ b e e') (hd : 0 < d)
    (he : near e p s) (he' : near e' q s)
    (hs : s ≤ boxMargin (lower d) d⁻¹ d) :
    ‖p.2‖ ∈ Icc (lower d/2) (2*d⁻¹) ∧ ‖q.2‖ ∈ Icc (lower d/2) (2*d⁻¹) ∧
      d/(d⁻¹)^2/2 ≤ ‖unitDir p.2 + unitDir q.2‖ := by
  obtain ⟨L,hL,R,hR,hp,hq,_,hang⟩ := A.witnesses
  have h1 := he L hL
  have h2 := he' R hR
  rw [Prod.dist_eq] at h1 h2
  exact aperture_from_gap (lower_pos hd) hd hp hq hang ((le_of_max_le_right h1).trans hs)
    ((le_of_max_le_right h2).trans hs)

end Helmholtz.Nontrapping.ShellGain.Late
end
