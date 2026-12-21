import HourCAssembly
import HourCAway
import HourCGlobalLaws

/-!
Section 6, Lemma 6.2, off-axis elimination for the actual lens.
The ordinary calculus laws below do not refer to the lens, its number
of copies, incidence, resolvents, mode tables or a decay target. The
proof constructs all those objects and estimates on the physical disk.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin Optics select)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p l m : ℕ} {h : LensData r p} {δ c : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)} {A : Op ℂ LocalOp}
    {M : Model ℂ} {bg : M.Background} {hc : 0 < c}
    {T U : Operators J Directions X} {v u : Window J → X}

/-- Analytic inputs to the separated-mode argument from Zworski's
ordinary semiclassical calculus, Chapters 4, 8 and 12. -/
structure StandardRules (A : Op ℂ LocalOp) : Prop where
  unit : UnitCutoff A
  infinity : InfinityPrinciple A
  regular : CutRegular A
  globalLaws : GlobalLaws A
  weyl : WeylSupport A

set_option maxHeartbeats 1800000 in
def diskCalculus (o : Optics F A lee B) (d : Margin h δ)
    (rules : StandardRules A) (J : ℕ) :
    Calculus (graphFlow o rules.unit rules.infinity rules.regular d
      (rules.globalLaws.left (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) J))
      (diskChart (medium h) (Real.sqrt δ)) where
  positive := Real.sqrt_pos.mpr d.pos
  patch := physicalPatch A (select δ) (data_of_optics o h)
    (patchClass (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) J)
  Q := quantize (disk_margin h).1 (Real.sqrt_pos.mpr d.pos)
  T := symbolDy (medium h) (Real.sqrt δ)
  U := symbolP rules.globalLaws.ordinary (data_of_optics o h) (Real.sqrt_pos.mpr d.pos)
  tameT := symbolDy_stable _ _
  tameU := symbolP_stable rules.globalLaws.ordinary (data_of_optics o h) (Real.sqrt_pos.mpr d.pos)
  rep := extract (medium h) (Real.sqrt δ)
  zero := extract_zero _ _
  extract _ _ hT := (generated_order rules.globalLaws.symbols hT).extraction _
  represent _ _ hT _ _ hv :=
    reconstructed d rules.globalLaws.symbols (generated_order rules.globalLaws.symbols hT) hv.1
  applyQ l f hf := Generated.symbol l f hf
  kernel := (rules.globalLaws.left (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) J).loose
  norm _ _ hv := hv.1.1.1
  range := quantized_range (disk_margin h).1 (Real.sqrt_pos.mpr d.pos)
  away _ _ hf := physical_away o d rules.regular rules.weyl rules.globalLaws.symbols hf
  vertical _ f _ _ v _ := physical_vertical (A := A) (q := select δ) (data_of_optics o h)
    (disk_margin h).1 (Real.sqrt_pos.mpr d.pos)
    (patchClass (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) J) f v
  unshifted _ _ hf _ _ hv :=
    physical_commutator rules.globalLaws.ordinary o d rules.globalLaws.symbols hf hv.1 hv.2

theorem realized_windows (o : Optics F A lee B) (d : Margin h δ) (rules : StandardRules A) :
    WindowRules h F A (select δ) (diskChart (medium h) (Real.sqrt δ)) := by
  intro J _
  exact ⟨patchClass (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) J,physicalP (medium h),
    graphFlow o rules.unit rules.infinity rules.regular d
      (rules.globalLaws.left (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) J),⟨diskCalculus o d rules J⟩⟩

theorem realized (o : Optics F A lee B) (m : Margin h δ) (rules : StandardRules A) :
    Elimination h F A (select δ) :=
  elimination h F A (select δ) (diskChart (medium h) (Real.sqrt δ)) (realized_windows o m rules)

theorem realized_decay (o : Optics F A lee B) (m : Margin h δ) (rules : StandardRules A)
    (J : ℕ) (hJ : 3 ≤ J) (a : ℝ) (ha : 0 < a) :
    let M := medium h
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ x y,
      ∀ n : ℕ, (n+1)%2=1 → n+1 < 2*r →
      ‖readTerm M N k (F k) n x (offAxis M k (F k) A (select δ false) (select δ true) y)‖ ≤ N^(-a) :=
  off_axis_decay h F A (select δ) (data_of_optics o h).gps (realized o m rules) J hJ a ha

#print axioms diskCalculus
#print axioms realized_windows
#print axioms realized
#print axioms realized_decay
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
