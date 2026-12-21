import FinishCrossStaticWords

/-! main.tex 809–830, class C.
§§4.1–4.4. All single-scale input is collected in Rules.
The h-dependent estimates consumed by the original construction
are outputs of Rules.reduce. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean

def Word.attach (s : Side) (w : Word) : Word :=
  match s with
  | .before => .mul .spectral w
  | .after => .mul w .spectral

def oneLeft : Word := .input false true
def oneRight : Word := .input true false
def pair : Word := .mul oneLeft oneRight

def tests : List Word :=
  [pair.attach .before,pair.attach .after,oneLeft.attach .before,oneLeft.attach .after,
    oneRight.attach .before,oneRight.attach .after]

theorem tests_local : ∀ w ∈ tests, Word.localized w := by
  intro w hw
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Word.attach,pair,oneLeft,oneRight,Word.localized]

variable {Q : Quantizer} {L N F j : ℕ} {c C B D h : ℝ} {a b : Pair → ℝ}
    {m : Plane → ℝ} {J : Op} {f : 𝓢(ℝ,ℂ)}

theorem operator_attach (s : Side) (w : Word) (ε : ℝ) (P : Op) (a b : Pair → ℝ) :
    (w.attach s).operator ε P a b = s.place P (w.operator ε P a b) := by
  cases s <;> rfl

theorem first_attach (s : Side) (w : Word) (q a b : Pair → ℝ) :
    (w.attach s).first q a b = First.attach s q (w.first q a b) := by
  cases s <;> rfl

theorem transport_place (hh : 0 < h) (s : Side) (X Y : Op) :
    transport hh (s.place X Y) = s.place (transport hh X) (transport hh Y) := by
  cases s <;> simp only [Side.place,map_mul]

theorem transport_word (p : Left Q) (hh : 0 < h) (P : Op) (w : Word)
    {R S : ℝ} (ha : Limited R a) (hb : Limited S b) :
    transport hh (w.operator h P a b) =
      w.operator (gap h) (transport hh P) (a ∘ scalePhase h) (b ∘ scalePhase h) := by
  induction w with
  | spectral => rfl
  | input r t =>
    cases r
    · cases t
      · exact transport_action p hh ha
      exact (transport_adjoint hh _).trans (congrArg (fun X : Op => X†)
        (transport_action p hh ha))
    cases t
    · exact transport_action p hh hb
    exact (transport_adjoint hh _).trans (congrArg (fun X : Op => X†)
      (transport_action p hh hb))
  | mul u v hu hv => rw [Word.operator,map_mul,hu,hv,Word.operator]

theorem scale_first (s : Side) (w : Word)
    (hv : w = pair ∨ w = oneLeft ∨ w = oneRight)
    (p : Left Q) (hh : 0 < h) {q : Pair → ℝ} (hq : ContDiff ℝ ∞ q)
    {R S : ℝ} (ha : Limited R a) (hb : Limited S b) :
    transport hh (First.operator h ((w.attach s).first q a b)) =
      First.operator (gap h) ((w.attach s).first (q ∘ scalePhase h)
        (a ∘ scalePhase h) (b ∘ scalePhase h)) := by
  obtain ⟨U,hU⟩ := limit_of_compact (ha.smooth.comp (scalePhase h).contDiff)
    (compact_scale hh ha.pure.compact)
  obtain ⟨V,hV⟩ := limit_of_compact (hb.smooth.comp (scalePhase h).contDiff)
    (compact_scale hh hb.pure.compact)
  have ht := hq.comp (scalePhase h).contDiff
  rw [first_attach,first_attach]
  rcases hv with rfl | rfl | rfl
  · have he (q a b : Pair → ℝ) : pair.first q a b = ⟨a*b,adjointTerm a b⟩ := first_pair a b
    rw [he,he,first_leading hh s hq (ha.mul hb.smooth) (limited_adj ha hb.smooth),
      first_leading (step_pos hh) s ht (hU.mul hV.smooth) (limited_adj hU hV.smooth),
      transport_leading p hh s hq (ha.mul hb.smooth) (limited_adj ha hb.smooth),
      adj_scale h ha.smooth hb.smooth] <;> rfl
  · have he (q a b : Pair → ℝ) : oneLeft.first q a b = ⟨a,mixedTrace a⟩ := rfl
    rw [he,he,first_leading hh s hq ha (limited_trace ha),
      first_leading (step_pos hh) s ht hU (limited_trace hU),
      transport_leading p hh s hq ha (limited_trace ha),trace_scale h ha.smooth]
  have he (q a b : Pair → ℝ) : oneRight.first q a b = ⟨b,0⟩ := rfl
  rw [he,he,first_leading hh s hq hb (Limited.zero S),
    first_leading (step_pos hh) s ht hV (Limited.zero V),
    transport_leading p hh s hq hb (Limited.zero S)]
  change leading _ _ _ _ (unit h • (0 : Pair → ℝ)) = _
  rw [smul_zero]

set_option maxHeartbeats 1600000 in
theorem scalar_tests (p : Left Q)
    (v : ∀ f : 𝓢(ℝ,ℂ), (∀ t, star (f t) = f t) → ∀ L N : ℕ, ∃ j F : ℕ,
      ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B → ∃ D > (0:ℝ),
        ∀ w ∈ tests, Estimate w f L N j F c C B D) : ScalarTaylor := by
  intro f hf L N
  obtain ⟨j,F,hj⟩ := v f hf L N
  refine ⟨j,F,?_⟩
  intro c C B hc hC hB
  obtain ⟨D,hD,hv⟩ := hj c C B hc hC hB
  refine ⟨D,hD,?_⟩
  intro h r m hm J hJ hs a b ha ha' hb hb' ja jb s
  obtain ⟨R,hR⟩ := limit_of_compact ha ha'
  obtain ⟨S,hS⟩ := limit_of_compact hb hb'
  obtain ⟨hr,ht⟩ := resolve r.1 hm hc hC hJ
  let q := (fun t => (f t).re) ∘ reciprocal m
  have hq : ContDiff ℝ ∞ q := smooth_profile hm.smooth (fun x => hc.trans_le (hm.values x).1) f
  have go (w : Word) (hw : w = pair ∨ w = oneLeft ∨ w = oneRight) :
      Taylor (fun _ => m) a b h L N F D
        ((w.attach s).operator h (smooth J f) a b)
        (First.operator h ((w.attach s).first q a b)) := by
    have he : w.attach s ∈ tests := by
      rcases hw with rfl | rfl | rfl <;> cases s <;> simp [tests]
    have ho := hv _ he _ (step_range r) _ (coefficient hm) _ hr ht
      _ _ (ha.comp (scalePhase h).contDiff) (compact_scale r.1 ha')
      (hb.comp (scalePhase h).contDiff) (compact_scale r.1 hb') ja jb
    apply taylor p r.1
    rw [transport_word p r.1 _ _ hR hS,transport_cfc r.1 f hs ht,
      scale_first s w hw p r.1 hq hR hS]
    rw [reciprocal_scale] at ho
    exact ho
  have h₁ := go pair (Or.inl rfl)
  have h₂ := go oneLeft (Or.inr (Or.inl rfl))
  have h₃ := go oneRight (Or.inr (Or.inr rfl))
  have hp : pair.first q a b = ⟨a*b,adjointTerm a b⟩ := first_pair a b
  have hl : oneLeft.first q a b = ⟨a,mixedTrace a⟩ := rfl
  have hu : oneRight.first q a b = ⟨b,0⟩ := rfl
  rw [operator_attach,first_attach,hp,first_leading r.1 s hq (hR.mul hb)
    (limited_adj hR hb)] at h₁
  rw [operator_attach,first_attach,hl,first_leading r.1 s hq hR (limited_trace hR)] at h₂
  rw [operator_attach,first_attach,hu,first_leading r.1 s hq hS (Limited.zero S)] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem scalar (p : Left Q) (v : LocalCalculus) : ScalarTaylor :=
  scalar_tests p (fun f hf L N => finite_estimates v f hf L N tests tests_local)

/-- External ordinary inputs. Every symbol calculus assertion is in
one Euclidean coordinate system at one parameter ε. -/
structure Rules (Q : Quantizer) : Prop where
  normalization : Left Q
  products : Products Q
  spectral : Spectral Q
  localFormula : LocalCalculus
  positivity : Positive Q

theorem Rules.reduce (p : Rules Q) :
    ∃ R : Quantizer, Left R ∧ Composition R ∧ Functional R ∧ ScalarTaylor ∧ Lower R :=
  ⟨pull Q,left p.normalization,Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.products p.products,functional p.products.linear p.spectral,
    scalar p.normalization p.localFormula,lower p.positivity⟩

#print axioms tests_local
#print axioms operator_attach
#print axioms first_attach
#print axioms transport_place
#print axioms transport_word
#print axioms scale_first
#print axioms scalar
#print axioms Rules.reduce
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean
end




/-! Local jet accounting for the left calculus in §4.2.
We work with the formal differentiated monomials. The analytic existence
of the expansion and its uniform operator remainder are separate questions. -/
noncomputable section
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean
namespace LocalDegree

/-- Possible differentiated medium factors in the three terms of the
left symbol of m^(-1/2)(-ε²Δ)m^(-1/2). Factors without derivatives,
including powers of m, are retained in the scalar coefficient. -/
inductive Piece : ℕ → List ℕ → Prop
  | principal : Piece 0 []
  | first : Piece 1 [1]
  | laplace : Piece 2 [2]
  | square : Piece 2 [1,1]

/-- x-differentiation of the resolvent coefficient either differentiates
a scalar function of m or a previously differentiated medium factor.
The recurrence for the inverse uses ∂ξ^k of piece r and ∂x^k of
the earlier inverse term. Its denominator has differential order zero.
ξ-differentiation on the inverse only affects scalar coefficients. -/
inductive Inverse : ℕ → ℕ → List ℕ → Prop
  | principal : Inverse 0 0 []
  | chain {j x d} (h : Inverse j x d) : Inverse j (x+1) (1::d)
  | product {j x a b n} (h : Inverse j x (a ++ n::b)) :
      Inverse j (x+1) (a ++ (n+1)::b)
  | solve {j k r d e} (u : Piece r d) (h : Inverse j k e)
      (hp : 0 < r+k) (hk : r+k ≤ 2) : Inverse (j+r+k) 0 (d++e)

theorem Piece.degree {r d} (h : Piece r d) : d.sum = r ∧ d.length ≤ r := by
  cases h <;> decide

theorem Inverse.degree {j x d} (h : Inverse j x d) :
    d.sum = j+x ∧ d.length ≤ j+x := by
  induction h with
  | principal => simp
  | chain _ ih => simp only [List.sum_cons,List.length_cons]; omega
  | product _ ih =>
    simp only [List.sum_append,List.sum_cons,List.length_append,List.length_cons] at ih ⊢
    omega
  | solve u _ _ _ ih =>
    have hu := u.degree
    rw [List.sum_append,List.length_append]
    omega

/-- Number of test symbol factors, including undifferentiated ones. -/
def inputs : Word → ℕ
  | .spectral => 0
  | .input _ _ => 1
  | .mul a b => inputs a + inputs b

/-- The differential rule for an ordinary left product, including a
possibly adjointed test. Indices are expansion order, number of extra
spatial derivatives and number of extra momentum derivatives. -/
inductive Term : Word → ℕ → ℕ → ℕ → List Leaf → Prop
  | spectral {j x d} (p : ℕ) (h : Inverse j x d) :
      Term .spectral j x p (d.map Leaf.field)
  | input (r t : Bool) (s : Slots) {j x p : ℕ}
      (ht : t = false → j = 0)
      (hs : s.spatial.card = x+j) (hn : s.n = x+j+(p+j)) :
      Term (.input r t) j x p [.input r s]
  | compose {a b i j x y p q r d e}
      (u : Term a i x (p+r) d) (v : Term b j (y+r) q e) :
      Term (.mul a b) (i+j+r) (x+y) (p+q) (d++e)

private theorem fields (d : List ℕ) :
    ((d.map Leaf.field).map Leaf.space).sum = d.sum ∧
    ((d.map Leaf.field).map momentum).sum = 0 := by
  induction d with
  | nil => simp
  | cons n d ih => simpa [Leaf.space,momentum,Leaf.count] using ih

variable {w : Word} {j x p : ℕ} {d : List Leaf}

theorem Term.degree (h : Term w j x p d) :
    (d.map Leaf.space).sum = x+j ∧ (d.map momentum).sum ≤ p+j ∧
    d.length ≤ inputs w + x+j := by
  induction h with
  | spectral p h =>
    obtain ⟨hs,hl⟩ := h.degree
    rw [(fields _).1,(fields _).2,List.length_map,inputs]
    omega
  | input r t s ht hs hn =>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,inputs,momentum,Leaf.count,Leaf.space]
    omega
  | compose _ _ ih ik =>
    simp only [List.map_append,List.sum_append,List.length_append,inputs]
    omega

private theorem count_sum (d : List Leaf) :
    (d.map Leaf.count).sum = (d.map Leaf.space).sum + (d.map momentum).sum := by
  induction d with
  | nil => simp
  | cons l d ih =>
    have hl : l.space ≤ l.count := by
      cases l with
      | field => exact le_rfl
      | input _ s =>
        simpa [Leaf.space,Leaf.count] using Finset.card_le_univ s.spatial
    simp only [List.map_cons,List.sum_cons,ih,momentum]
    omega

theorem Term.derivative_order (h : Term w j x p d) {l : Leaf} (hl : l ∈ d) :
    l.count ≤ 2*j+x+p := by
  obtain ⟨a,b,hb⟩ := List.append_of_mem hl
  have ht := count_sum d
  have hd := h.degree
  have hh : l.count ≤ (d.map Leaf.count).sum := by
    rw [hb,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  omega

theorem tests_inputs (hw : w ∈ tests) : inputs w ≤ 2 := by
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Budgets for all six products. Neither depends on the particular
medium, scaling parameter, frequency, or seminorm bounds. -/
theorem Term.budget {i k L N : ℕ} (h : Term w (i+2) x p d) (hw : w ∈ tests)
    (hi : i < L) (hk : k ≤ N) (hx : x+p = k) :
    d.length ≤ L+N+3 ∧ ∀ l ∈ d, l.count ≤ 2*L+N+2 := by
  have hd := h.degree
  have hw' := tests_inputs hw
  refine ⟨by omega,?_⟩
  intro l hl
  have := h.derivative_order hl
  omega

end LocalDegree
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean

end


/-! A compact coordinate chart for zeroth-order coefficients in §4.2.
The reciprocal spectral variable has a nonsingular extension on the full
compact box. No bound on the location of the test supports is involved. -/
noncomputable section
open Set
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Exterior
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

abbrev Chart := ℝ × ℝ × Plane

def chart (s : ℝ) (ξ : Plane) : Chart :=
  let t := (Real.sqrt (1+‖ξ‖^2))⁻¹
  (s,t,t • ξ)

def box (c C : ℝ) : Set Chart :=
  Icc c C ×ˢ Icc 0 1 ×ˢ Metric.closedBall 0 1

theorem box_compact (c C : ℝ) : IsCompact (box c C) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

variable {s c C : ℝ} {y : Chart}

theorem chart_mem (hs : s ∈ Icc c C) (ξ : Plane) : chart s ξ ∈ box c C := by
  have ht : 1 ≤ Real.sqrt (1+‖ξ‖^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ξ‖])
  have hp : 0 < Real.sqrt (1+‖ξ‖^2) := one_pos.trans_le ht
  have hξ : ‖ξ‖ ≤ Real.sqrt (1+‖ξ‖^2) := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨hs,⟨inv_nonneg.mpr hp.le,inv_le_one_of_one_le₀ ht⟩,?_⟩
  change (Real.sqrt (1+‖ξ‖^2))⁻¹ • ξ ∈ Metric.closedBall (0 : Plane) 1
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hp,mul_one]
  exact hξ

def denom (y : Chart) : ℝ := 1+(y.1-1)*y.2.1^2
def parameter (y : Chart) : ℝ := y.1*y.2.1^2 / denom y

theorem denom_lower (hy : y ∈ box c C) : min 1 c ≤ denom y := by
  have hs : c ≤ y.1 := hy.1.1
  have ht : y.2.1^2 ≤ 1 := by nlinarith [hy.2.1.1,hy.2.1.2]
  unfold denom
  rcases le_total 1 y.1 with h|h
  · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y.2.1)])
  have hp := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht)
  exact (min_le_right _ _).trans (by nlinarith)

theorem parameter_continuous (hc : 0 < c) : ContinuousOn parameter (box c C) := by
  apply ContinuousOn.div
  · fun_prop
  · unfold denom
    fun_prop
  exact fun _ hy => ((lt_min one_pos hc).trans_le (denom_lower hy)).ne'

theorem parameter_eq (m : Plane → ℝ) (z : Pair) (hm : 0 < m z.1) :
    parameter (chart (m z.1) z.2) = reciprocal m z := by
  simp only [parameter,denom,chart,reciprocal,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+‖z.2‖^2)]
  have h : 0 < 1+‖z.2‖^2 := by positivity
  have he : 1+(m z.1-1)*(1+‖z.2‖^2)⁻¹ = (m z.1+‖z.2‖^2)/(1+‖z.2‖^2) := by
    field_simp
    ring
  rw [he]
  field_simp

/-- A fixed finite list of continuous coordinate coefficients has a
uniform bound over the whole family. -/
theorem coefficient_bound {M : ℕ} (g : Chart → Fin M → ℂ)
    (hg : ContinuousOn g (box c C)) :
    ∃ E ≥ (0:ℝ), ∀ s ∈ Icc c C, ∀ ξ : Plane, ∀ l, ‖g (chart s ξ) l‖ ≤ E := by
  obtain ⟨E,hE⟩ := (box_compact c C).exists_bound_of_continuousOn hg
  refine ⟨max 0 E,le_max_left _ _,?_⟩
  intro s hs ξ l
  exact (norm_le_pi_norm _ l).trans ((hE _ (chart_mem hs ξ)).trans (le_max_right _ _))

#print axioms parameter_eq
#print axioms coefficient_bound
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

end


/-! The pointwise differential formula in the ordinary left calculus
gives the norm estimate needed for the moving medium. Only scalar
coordinate coefficients occur in the hypothesis. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

abbrev Entry := Leaf × (ℕ → Fin 2)
abbrev Coord := Bool × Fin 2

def readCoord (z : Pair) (r : Coord) : ℝ := if r.1 then z.1 r.2 else z.2 r.2

theorem readCoord_le (z : Pair) (r : Coord) : ‖readCoord z r‖ ≤ ‖z‖ := by
  unfold readCoord
  split
  · exact (PiLp.norm_apply_le _ _).trans (norm_fst_le z)
  exact (PiLp.norm_apply_le _ _).trans (norm_snd_le z)

def factor (m : Plane → ℝ) (a b : Pair → ℝ) (z : Pair) : Entry → ℝ
  | (.field j,e) => iteratedFDeriv ℝ j m z.1 (fun i => EuclideanSpace.single (e i.val) 1)
  | (.input r s,_) => iteratedFDeriv ℝ s.n (if r then b else a) z s.axis

variable {m : Plane → ℝ} {a b : Pair → ℝ} {z : Pair} {w : Word}
    {i k L N M : ℕ} {E : ℝ} {u : Symbol}

theorem factor_le (e : Entry) :
    ‖factor m a b z e‖ ≤ ordinary m a b z e.1 := by
  obtain ⟨l,d⟩ := e
  cases l with
  | input => exact le_rfl
  | field j =>
    have h := (iteratedFDeriv ℝ j m z.1).le_opNorm
      (fun i => EuclideanSpace.single (d i.val) 1)
    simpa [factor,ordinary,PiLp.norm_single] using h

theorem tensor_le (d : List Entry) :
    ‖(d.map (factor m a b z)).prod‖ ≤
      ((d.map Prod.fst).map (ordinary m a b z)).prod := by
  induction d with
  | nil => simp
  | cons e d ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul]
    exact mul_le_mul (factor_le e) ih (norm_nonneg _) ((norm_nonneg _).trans (factor_le e))

/-- Coordinate contraction at a point. The identity retains the sign
and complex phase of each coefficient. No bound on the number or
orders of differentiated factors is included in this hypothesis. -/
def Formula (m : Plane → ℝ) (a b : Pair → ℝ) (z : Pair)
    (w : Word) (j k M : ℕ) (E : ℝ) (u : Symbol) :=
  ∃ n : ℕ, n ≤ M ∧ ∃ c : Fin n → ℂ, ∃ d : Fin n → List Entry, ∃ t : Fin n → Fin k → Coord,
    (∀ l, ‖c l‖ ≤ E) ∧
    (∀ l, ∃ x p, x+p = k ∧ Term w j x p ((d l).map Prod.fst)) ∧
    ∀ v : Fin k → Pair, iteratedFDeriv ℝ k u z v =
      ∑ l, c l * ((List.prod ((d l).map (factor m a b z)) : ℝ) : ℂ) *
        ((∏ r, readCoord (v r) (t l r) : ℝ) : ℂ)

theorem Formula.derivatives (h : Formula m a b z w (i+2) k M E u)
    (hw : w ∈ tests) (hi : i < L) (hk : k ≤ N) (he : 0 ≤ E) :
    Derivatives m a b z (i+2) k (L+N+3) (M*E) ‖iteratedFDeriv ℝ k u z‖ := by
  obtain ⟨n,hn,c,d,t,hc,hd,ht⟩ := h
  refine ⟨n,fun l => ‖c l‖,fun l => (d l).map Prod.fst,?_,?_,?_⟩
  · intro l
    obtain ⟨x,p,hx,ha⟩ := hd l
    exact ⟨(ha.budget hw hi hk hx).1,x,p,hx,ha.degree.1,ha.degree.2.1⟩
  · simp only [abs_norm]
    calc
      _ ≤ ∑ _l : Fin n, E := Finset.sum_le_sum fun l _ => hc l
      _ = n * E := by simp
      _ ≤ M * E := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he
  simp only [abs_norm]
  have hpos (l : Fin n) :
      0 ≤ (((d l).map Prod.fst).map (ordinary m a b z)).prod :=
    (norm_nonneg _).trans (tensor_le (d l))
  apply ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _) (hpos l))
  intro v
  rw [ht,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro l _
  simp only [norm_mul,Complex.norm_real,norm_prod]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (tensor_le (d l)) (norm_nonneg _))
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => readCoord_le _ _))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (hpos l))

#print axioms Formula.derivatives
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

end



/-! An independent reduction of the six local products in §4.2.
The input below is conditional. In particular, the finite operator
remainder is not a consequence of a formal symbol calculation. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

/-- Exact ordinary coordinate identity with a fixed coefficient table. -/
def Identity {M : ℕ} (g : Chart → Fin M → ℂ) (w : Word)
    (m : Plane → ℝ) (a b : Pair → ℝ) (z : Pair) (j k : ℕ) (u : Symbol) :=
  ∃ n : ℕ, n ≤ M ∧ ∃ σ : Fin n → Fin M, ∃ d : Fin n → List Entry, ∃ t : Fin n → Fin k → Coord,
    (∀ l, ∃ x p, x+p = k ∧ Term w j x p ((d l).map Prod.fst)) ∧
    ∀ v : Fin k → Pair, iteratedFDeriv ℝ k u z v =
      ∑ l, g (chart (m z.1) z.2) (σ l) * ((List.prod ((d l).map (factor m a b z)) : ℝ) : ℂ) *
        ((∏ r, readCoord (v r) (t l r) : ℝ) : ℂ)

/-- Remaining ordinary symbolic calculus input. The coefficient table
is fixed before the medium and the supports. It can be enlarged by zeros
to cover all derivative orders k ≤ N. -/
def OrdinarySix :=
  ∀ w ∈ tests, ∀ f : 𝓢(ℝ,ℂ), (∀ t, star (f t) = f t) →
    ∀ L N : ℕ, ∃ j M : ℕ, ∃ g : Chart → Fin M → ℂ,
    ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
    ContinuousOn g (box c C) ∧ ∃ D > (0 : ℝ),
    ∀ ε, InRange ε → ∀ m : Plane → ℝ, Coefficient c C B j m →
    ∀ J, IsResolvent m ε J → IsSelfAdjoint J →
    ∀ a b : Pair → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      ContDiff ℝ ∞ b → HasCompactSupport b → FixedJets j B a → FixedJets j B b →
    ∃ u : ℕ → Symbol,
    (∀ i < L, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i) ∧
      ∀ k ≤ N, ∀ z, Identity g w m a b z (i+2) k (u i)) ∧
    ‖w.operator ε (smooth J f) a b -
      (First.operator ε (w.first ((fun t => (f t).re) ∘ reciprocal m) a b) +
        ∑ i ∈ Finset.range L, ε^(i+2) • leftComplex ε (u i))‖ ≤ D*ε^(L+2)

theorem OrdinarySix.single (p : OrdinarySix) {w : Word} (hw : w ∈ tests)
    (f : 𝓢(ℝ,ℂ)) (hf : ∀ t, star (f t) = f t) (L N : ℕ) :
    ∃ j : ℕ, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
      ∃ D > (0:ℝ), Estimate w f L N j (L+N+3) c C B D := by
  obtain ⟨j,M,g,hg⟩ := p w hw f hf L N
  refine ⟨j,?_⟩
  intro c C B hc hC hB
  obtain ⟨hcont,D,hD,hr⟩ := hg c C B hc hC hB
  obtain ⟨E,hE,hg'⟩ := coefficient_bound g hcont
  refine ⟨max D (M*E),hD.trans_le (le_max_left _ _),?_⟩
  intro ε r m hm J hJ hs a b ha ha' hb hb' ja jb
  obtain ⟨u,hu,he⟩ := hr ε r m hm J hJ hs a b ha ha' hb hb' ja jb
  refine ⟨u,?_,he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg r.1.le _))⟩
  intro i hi
  obtain ⟨hd,hk,ht⟩ := hu i hi
  refine ⟨hd,hk,?_⟩
  intro k hN z
  have h : Formula m a b z w (i+2) k M E (u i) := by
    obtain ⟨n,hn,σ,d,t,h₁,h₂⟩ := ht k hN z
    exact ⟨n,hn,fun l => g (chart (m z.1) z.2) (σ l),d,t,
      fun l => hg' _ (hm.values _) _ _,h₁,h₂⟩
  obtain ⟨n,v,d,hv,hc',ht'⟩ := h.derivatives hw hi hN hE
  exact ⟨n,v,d,hv,hc'.trans (le_max_right _ _),ht'⟩

theorem OrdinarySix.common (p : OrdinarySix) (f : 𝓢(ℝ,ℂ)) (hf : ∀ t, star (f t) = f t)
    (L N : ℕ) (W : List Word) (hW : ∀ w ∈ W, w ∈ tests) :
    ∃ j : ℕ, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B → ∃ D > (0:ℝ),
      ∀ w ∈ W, Estimate w f L N j (L+N+3) c C B D := by
  induction W with
  | nil =>
    refine ⟨0,fun _ _ _ _ _ _ => ⟨1,one_pos,?_⟩⟩
    simp
  | cons w W ih =>
    obtain ⟨j,h₁⟩ := p.single (hW w (by simp)) f hf L N
    obtain ⟨i,h₂⟩ := ih (fun v h => hW v (List.mem_cons_of_mem w h))
    refine ⟨max j i,?_⟩
    intro c C B hc hC hB
    obtain ⟨D,hD,hv⟩ := h₁ c C B hc hC hB
    obtain ⟨E,hE,ht⟩ := h₂ c C B hc hC hB
    refine ⟨max D E,hD.trans_le (le_max_left _ _),?_⟩
    intro v hm
    rcases List.mem_cons.mp hm with rfl | he
    · exact hv.mono (le_max_left _ _) le_rfl (le_max_left _ _)
    exact (ht _ he).mono (le_max_right _ _) le_rfl (le_max_right _ _)

#print axioms OrdinarySix.common
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

end

noncomputable section
open Helmholtz.StaticConstruction Helmholtz.StaticConstruction.Standard
open Helmholtz.StaticConstruction.Standard.Fixed
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree

theorem six_scalar {Q : Quantizer} (l : Left Q) (t : OrdinarySix) : ScalarTaylor := by
  apply scalar_tests l
  intro χ hχ L N
  obtain ⟨j,hj⟩ := t.common χ hχ L N tests (fun _ hw => hw)
  exact ⟨j,L+N+3,hj⟩

theorem six_static {Q : Quantizer} (l : Left Q) (z : Products Q)
    (f : Spectral Q) (t : OrdinarySix) (g : Positive Q) : StaticFacts :=
  Fixed.rules (left l) (products z) (functional z.linear f) (six_scalar l t) (lower g)

#print axioms six_scalar

#print axioms Term.budget
#print axioms six_static
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end

