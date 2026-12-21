import NextA1Differential

/-!
Ordinary static left product for two unrelated real amplitudes with
constant exterior values and one real spectral multiplier. We separate
the scalar exterior term exactly. No Poisson bracket estimate or
Heisenberg evolution is assumed.
-/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test Helmholtz.P1S4Exterior Helmholtz.P1S4Evolution
open scoped InnerProduct ContDiff SchwartzMap
namespace Helmholtz.StaticConstruction.Standard

def dx (f : Pair → ℝ) (z : Pair) : Plane :=
  WithLp.toLp 2 (fun i =>
    deriv (fun r : ℝ => f (z.1+r • EuclideanSpace.single i 1,z.2)) 0)

def dp (f : Pair → ℝ) (z : Pair) : Plane :=
  WithLp.toLp 2 (fun i =>
    deriv (fun r : ℝ => f (z.1,z.2+r • EuclideanSpace.single i 1)) 0)

def hamiltonian (f : Pair → ℝ) (z : Pair) : Pair := (dp f z,-dx f z)

theorem identify {f : Pair → ℝ} {V : Pair → Pair} (h : Canonical f V) :
    hamiltonian f = V := by
  funext z
  apply Prod.ext
  · ext i
    change deriv (fun r : ℝ => f (z.1,z.2+r • EuclideanSpace.single i 1)) 0 = (V z).1 i
    rw [(h z _).1.deriv]
    simp [EuclideanSpace.inner_single_right]
  ext i
  change -deriv (fun r : ℝ => f (z.1+r • EuclideanSpace.single i 1,z.2)) 0 = (V z).2 i
  rw [(h z _).2.deriv]
  simp [EuclideanSpace.inner_single_right]

/-- The antisymmetric part of the left subprincipal product. -/
def skew (a b : Pair → ℝ) (z : Pair) : ℝ :=
  mixedTrace a z * b z - mixedTrace b z * a z +
    (inner ℝ (dp a z) (dx b z) - inner ℝ (dp b z) (dx a z))

theorem skew_self (a : Pair → ℝ) : skew a a = 0 := by
  funext z
  simp [skew]

def plusConstant (c : ℝ) (a : Pair → ℝ) (z : Pair) := c + a z

def quantizeConstant (h c : ℝ) (a : Pair → ℝ) : Op :=
  c • (1:Op) + action h a

def residue (c : ℝ) (a : Pair → ℝ) (z : Pair) := a z - c

def commonTerm (h : ℝ) (Q : Op) (q : Pair → ℝ) (a b : Pair → ℝ) (c : ℝ) :=
  let F := residue c (a*b)
  c • Q + action h (q * F) - Complex.I • ((h/2 : ℝ) • action h
    (mixedTrace q * F + q * (mixedTrace F + skew a b)))

def firstLeft (h : ℝ) (Q : Op) (q : Pair → ℝ) (a b : Pair → ℝ) (c : ℝ) :=
  commonTerm h Q q a b c - Complex.I • (h • action h
    (fun z => fderiv ℝ (a*b) z ((hamiltonian q z).1,0)))

def firstRight (h : ℝ) (Q : Op) (q : Pair → ℝ) (a b : Pair → ℝ) (c : ℝ) :=
  commonTerm h Q q a b c + Complex.I • (h • action h
    (fun z => fderiv ℝ (a*b) z (0,(hamiltonian q z).2)))

/-- [Z, Chapters 4,14], static left composition and smooth functional
calculus. The degree j term is a differential polynomial of spatial
degree j. A further k derivatives can raise the degree by at most k.
The two orders below place the spectral multiplier on opposite sides.
The truncation length, the test amplitudes and both constants at
infinity are arbitrary. -/
def SpectralProducts : Prop :=
  ∀ m, Elliptic m → ∀ g : 𝓢(ℝ,ℂ), (∀ t, star (g t) = g t) →
    ∀ (K : Set Index), IsCompact K →
    ∀ (a b : Index → Pair → ℝ), ContDiff ℝ ∞ (Function.uncurry a) →
    ContDiff ℝ ∞ (Function.uncurry b) →
    (∃ R, ∀ y ∈ K, Limited R (a y)) → (∃ R, ∀ y ∈ K, Limited R (b y)) →
    ∀ c d : ℝ, ∀ L N : ℕ, ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ K,
      let Q := smooth (P1S4Resolvent.resolvent (m h) h) g
      let q := (fun t => (g t).re) ∘ reciprocal (m h)
      let G := (quantizeConstant h c (a y))† * quantizeConstant h d (b y)
      let A := plusConstant c (a y)
      let B := plusConstant d (b y)
      Series m h L N C (Q*G) (firstLeft h Q q A B (c*d)) ∧
      Series m h L N C (G*Q) (firstRight h Q q A B (c*d))

end Helmholtz.StaticConstruction.Standard
end
