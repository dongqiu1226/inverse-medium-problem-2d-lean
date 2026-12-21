import HourAClosure

/-! The eventual chart constant may be enlarged *after* the two
physical row estimates. This keeps the constants P,B,C in the
measurements fixed and avoids a self-referential cost inequality. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open Set MeasureTheory LongChain

variable {h C J : ℝ} {n : ℕ} {T P D W : Op} {A : Fin n → Op}

def Envelope.enlarge (E : Envelope h C) (hh : 0 < h) (hc : C ≤ J) : Envelope h J :=
  ⟨E.p,E.q,E.J,E.jpos,E.cont,E.cont',E.pos,E.first,E.ceiling,E.ceiling',E.finite,E.finite',
    E.mass.trans hc,E.mass'.trans (mul_le_mul_of_nonneg_right hc hh.le)⟩

def Profiles.enlarge {E : Envelope h C} (Z : Profiles E) (hh : 0 < h) (hc : C ≤ J) :
    Profiles (E.enlarge hh hc) :=
  ⟨Z.d,Z.a,Z.w,Z.dc,Z.ac,Z.wc,Z.db,Z.ab,fun x => (Z.wb x).trans hc,Z.da,
    fun x y => (Z.dw x y).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩

def PatchSlice.enlarge (z : PatchSlice T P D W A h C) (hh : 0 < h) (hc : C ≤ J) :
    PatchSlice T P D W A h J :=
  ⟨z.env.enlarge hh hc,z.Z.enlarge hh hc,z.t,z.θ,z.p,z.V,z.full,z.principal,
    z.drep,z.wrep,z.trep,z.vrep,z.prep,z.qrep,z.elliptic,z.tc,z.tp,z.pc,z.pp,
    z.θc,z.θb,z.θone,
    fun j => (z.short j).trans (mul_le_mul_of_nonneg_right hc (by positivity)),
    fun j => (z.bounded j).trans hc,
    fun j => (z.localize j).trans (mul_le_mul_of_nonneg_right hc hh.le)⟩

end Helmholtz.Nontrapping.ShellGain

namespace Helmholtz.Nontrapping.ShellGain.Elliptic.Charts
open Set MeasureTheory LongChain Causal
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators ClassicalFacts)
open Helmholtz.Nontrapping.PhysicalPrior (Sobolev)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (measuredCost)

variable {κ : Type*} [PseudoMetricSpace κ] {N : ℕ} {S : Set Medium} {D : Operators}
    {U : Set (Plane → ℝ)} {a b δ J h₀ J' h₁ S₀ K k₀ d C P B R M : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {H : Radial.Profile}

def extend (X : Charts κ N S δ a b J h₀) (hc : J ≤ J') (hp : 0 < h₁) (hs : h₁ ≤ h₀) :
    Charts κ N S δ a b J' h₁ :=
  ⟨X.T,X.P,X.ℓ,X.φ,X.V,X.W,X.L,X.code,X.Z,X.w,X.l,X.r,X.γ,X.radius,
    X.compact,X.continuous,X.gap,X.bounds,X.rise,X.target,X.shell,X.smooth,X.support,
    X.annular,X.input,X.near,X.lower,X.upper,X.size.trans_le hc,hp,
    fun i h hh hu => (X.slice i h hh (hu.trans_le hs)).enlarge hh hc,X.tail,X.rapid⟩

theorem extended_bands (X : Charts κ N S δ a b J h₀) (hc : J ≤ J')
    (hp : 0 < h₁) (hs : h₁ ≤ h₀) (e : X.Bands D μ U S₀ K k₀ d C) :
    (X.extend hc hp hs).Bands D μ U S₀ K k₀ d C :=
  fun i h hh hu => e i h hh (hu.trans_le hs)

def extended_readings (X : Charts κ N S δ a b J h₀) (hc : J ≤ J')
    (hp : 0 < h₁) (hs : h₁ ≤ h₀) (r : X.Readings D μ P B) :
    (X.extend hc hp hs).Readings D μ P B :=
  fun i h hh hu j => r i h hh (hu.trans_le hs) j

theorem sobolev_closed (X : Charts κ N S δ a b J h₀) (c : ClassicalFacts H)
    (e : X.Bands D μ U S₀ K k₀ d C) (hk : 0 ≤ K) (hc : 0 ≤ C) (hp : 0 ≤ P) (hb : 0 ≤ B)
    (hr : 0 ≤ R) (hreg : ∀ x ∈ S, Sobolev (5/2) R x)
    (hx : ∀ x ∈ S, ∀ z, |x.n z| ≤ M) (r : X.Readings D μ P B) :
    RowCap S D 1 2 ∧ RawBlock S D := by
  obtain ⟨A,ha,hs⟩ := split_cost_exists
  let q := measuredCost P a b B (2*replCost A K b C (3*R))
  have hu : J ≤ max J q := le_max_left _ _
  exact (X.extend hu X.scale le_rfl).sobolev c
    (X.extended_bands hu X.scale le_rfl e) hk hc hp hb hr hreg hx ha hs
    (le_max_right _ _) (X.extended_readings hu X.scale le_rfl r)

end Helmholtz.Nontrapping.ShellGain.Elliptic.Charts
end
