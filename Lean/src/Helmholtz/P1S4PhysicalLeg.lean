import Helmholtz.P1S4MaskChoice

/-! Lemma 4.7, C. A physical leg selects a medium, two real
momentum cutoffs and an energy profile. No row, kernel estimate
or Fourier mask is an input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile
open Helmholtz.P1Path Helmholtz.P1S4Mean Helmholtz.P1S4Reference
open Helmholtz.P1S4RawProp
open scoped Real
namespace Helmholtz.P1S4Actual

structure PhysicalLeg (T d : ℝ) (Φ : Flow) (p q : Phase) where
  m : ℝ → Plane → ℝ
  Ψ : ℝ → Flow
  b : Symbol
  c : Symbol
  χ : ℝ → ℝ
  smooth : Smoothing m
  unique : LimitUniqueness m
  trajectory : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z)
  common : Close Ψ Φ
  energy : Profile χ
  out : Pure b
  incoming : Pure c
  start : near c p d
  finish : near b q d
  charts : P1S4Global.Charts m Ψ (fun _ => lift b) (fun _ => lift c) χ
    (localized (fixedOp b) (fixedOp c) (operator m χ)) T d

variable {T d : ℝ} {Φ : Flow} {p q : Phase}

def PhysicalLeg.W (L : PhysicalLeg T d Φ p q) := physical L.m L.b L.c L.χ

def PhysicalLeg.raw (L : PhysicalLeg T d Φ p q) : Leg T d Φ p q L.W :=
  leg L.smooth L.unique L.trajectory L.common L.energy L.out L.incoming
    L.start L.finish L.charts

theorem PhysicalLeg.arm (L : PhysicalLeg T d Φ p q) (hd : 0 < d) :
    Arm L.W (screen hd q) :=
  ⟨L.m,L.b,L.c,L.χ,_,rfl,L.out,L.incoming,L.energy,L.finish.plateau hd,by positivity,
    screen_real hd q⟩

theorem PhysicalLeg.center (L : PhysicalLeg T d Φ p q) (hd : 0 < d) :
    Center L.W (screen hd p) (screen hd q) :=
  ⟨L.m,L.b,L.c,L.χ,_,_,rfl,L.out,L.incoming,L.energy,L.finish.plateau hd,by positivity,
    screen_real hd q,L.start.plateau hd,by positivity⟩

#print axioms PhysicalLeg.raw
#print axioms PhysicalLeg.arm
#print axioms PhysicalLeg.center
end Helmholtz.P1S4Actual
end
