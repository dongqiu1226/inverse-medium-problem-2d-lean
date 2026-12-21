import Helmholtz.P1S6FieldReplacement

/-! Lemma 6.3, lines 2513–2555. Class C. On-shell operator relations restricted to the total field. These are the domain conditions needed to connect the abstract Weyl expansion to the differential operator. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
open Complex Difference

variable (e : OrthonormalBasis (Fin 2) ℝ E) (A : Op E (Act V)) (P D : CompOp E (Act V))
  (pair : V →L[ℝ] V →L[ℝ] H)

def OnShell (x : Regime) (r : ℕ) (v : V) : Prop :=
  ∃ Y : V → V, Y v = 0 ∧
  (∀ i < r, P x.h (input M.p 0 x) (input (M.T lee e i) 0 x) v =
    Y (M.localT lee e A i x v)) ∧
  (∀ i < r, D x.h (input (M.T lee e i) 0 x) (input M.p 0 x) v =
    M.localT lee e A i x (Y v)) ∧
  (∀ i < r, D x.h (input (M.C e i) 0 x) (input M.p 0 x) v =
    M.localC e A i x (Y v)) ∧
  (∀ i < r, ∀ z : ℂ, pair v (z • Y (M.localT lee e A i x v)) =
    pair (Y v) (z • M.localT lee e A i x v))

def atParam (x : Regime) (u : ℝ) (hu : |u| ≤ (x.N^3)⁻¹) : Regime :=
  ⟨x.N,u,x.h,x.hn,hu,x.hp⟩

def depth (m : ℕ) := loss m + 4

theorem point_error {m L : ℕ} {x : Regime} {C W : ℝ}
    {U v s : V} (J Y : Act V) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hp : ∀ u w, ‖pair u w‖ ≤ ‖u‖ * ‖w‖)
    (hag : M.Admissible x.N x.b)
    (hshell : M.OnShell lee e A P D pair x (depth m) v)
    (hv : v = U + J s)
    (ha : ∀ u w, pair u (M.incomingSum lee e A (depth m) x w) = pair (Y u) w)
    (hu : ‖U‖ ≤ W*x.h⁻¹) (hf : ‖v‖ ≤ W*x.h⁻¹) (hs : ‖s‖ ≤ W*x.h⁻¹)
    (he : ‖M.remainder lee e A P D (depth m) x‖ ≤ C*x.h^(depth m)*x.N^L)
    (hj : ‖(M.incomingSum lee e A (depth m) x).comp J‖ ≤ C*x.h^(depth m)*x.N^L)
    (hy : ‖Y.comp J‖ ≤ C*x.h^(depth m)*x.N^L) :
    ‖x.h⁻¹^2 • pair v (M.signal A x v) -
      sandwich pair x.h⁻¹ U (M.incomingSum lee e A (depth m) x)‖ ≤
      (3*C*W^2)*x.h^(loss m)*x.N^L := by
  obtain ⟨T,ht,hpt,htp,hcp,hg⟩ := hshell
  have hz := M.flux_zero lee e A P D pair x _ T v ht hpt htp hcp hg
  have hq := M.transport_operator lee e A P D (r:=depth m) (by unfold depth;omega) x hag
  have hh := x.hp
  have hn := zero_lt_one.trans_le x.hn
  have he' := replacement pair J Y (by positivity : 0 ≤ W*x.h⁻¹)
    (by positivity : 0 ≤ C*x.h^(depth m)*x.N^L) hp hq hz hv ha hu hf hs he hj hy
  change ‖x.h⁻¹^2 • pair v (M.signal A x v) -
    x.h⁻¹^2 • pair U (M.incomingSum lee e A (depth m) x U)‖ ≤ _
  rw [← smul_sub]
  exact replacement_power hh he'


#print axioms OnShell
#print axioms atParam
#print axioms depth
#print axioms point_error
end Model
end Helmholtz.Instability.P1Flow

