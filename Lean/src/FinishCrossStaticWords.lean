import FinishCrossStaticFirst

/-! main.tex 809–830, class C.
Ordinary local symbolic expansions, before scaling. A derivative
of order j in the symbolic product has j spatial and j momentum
derivatives. Pure momentum factors can be absorbed into the bounded
scalar coefficients. No decomposition into a particular derivation
tree or family of moving symbols is assumed. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean

/-- Finite products in the ordinary left calculus. -/
inductive Word
  | spectral
  | input (right adjoint : Bool)
  | mul (u v : Word)

def Word.localized : Word → Prop
  | .spectral => False
  | .input _ _ => True
  | .mul u v => u.localized ∨ v.localized

def Word.operator (ε : ℝ) (P : Op) (a b : Pair → ℝ) : Word → Op
  | .spectral => P
  | .input r t =>
    let X := action ε (if r then b else a)
    if t then X† else X
  | .mul u v => operator ε P a b u * operator ε P a b v

def Word.first (q a b : Pair → ℝ) : Word → First
  | .spectral => First.profile q
  | .input r t =>
    let u := if r then b else a
    ⟨u,if t then mixedTrace u else 0⟩
  | .mul u v => (first q a b u).product (first q a b v)

def momentum (l : Leaf) := l.count-l.space

def ordinary (m : Plane → ℝ) (a b : Pair → ℝ) (z : Pair) : Leaf → ℝ
  | .field j => ‖iteratedFDeriv ℝ j m z.1‖
  | .input r s => ‖iteratedFDeriv ℝ s.n (if r then b else a) z s.axis‖

def Derivatives (m : Plane → ℝ) (a b : Pair → ℝ) (z : Pair)
    (j k F : ℕ) (D t : ℝ) :=
  ∃ n : ℕ, ∃ c : Fin n → ℝ, ∃ d : Fin n → List Leaf,
    (∀ i, (d i).length ≤ F ∧ ∃ x p : ℕ, x+p = k ∧
      ((d i).map Leaf.space).sum = x+j ∧ ((d i).map momentum).sum ≤ p+j) ∧
    ∑ i, |c i| ≤ D ∧ t ≤ ∑ i, |c i| * ((d i).map (ordinary m a b z)).prod

def Remainder (m : Plane → ℝ) (a b : Pair → ℝ) (ε : ℝ) (L N F : ℕ)
    (D : ℝ) (X Y : Op) :=
  ∃ u : ℕ → Symbol,
    (∀ i < L, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i) ∧
      ∀ k ≤ N, ∀ z, Derivatives m a b z (i+2) k F D ‖iteratedFDeriv ℝ k (u i) z‖) ∧
    ‖X-(Y + ∑ i ∈ Finset.range L, ε^(i+2) • leftComplex ε (u i))‖ ≤ D*ε^(L+2)

def Estimate (w : Word) (f : 𝓢(ℝ,ℂ)) (L N j F : ℕ) (c C B D : ℝ) :=
  ∀ ε, InRange ε → ∀ m : Plane → ℝ, Coefficient c C B j m →
    ∀ J, IsResolvent m ε J → IsSelfAdjoint J →
    ∀ a b : Pair → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      ContDiff ℝ ∞ b → HasCompactSupport b → FixedJets j B a → FixedJets j B b →
      Remainder m a b ε L N F D (w.operator ε (smooth J f) a b)
        (First.operator ε (w.first ((fun t => (f t).re) ∘ reciprocal m) a b))

/-- [Z, Chapters 4, 14] finite local expansions of a single product.
The symmetric coefficient P = m^(-1/2) (-ε²Δ) m^(-1/2) has zero
Weyl subprincipal symbol. In the left convention the spectral factor
therefore starts with q - iε tr(∂x∂ξ q)/2. This convention, the
ordinary principal symbols, and the standard bidifferential degrees
are made explicit in First, Word.first and Derivatives. -/
def LocalCalculus :=
  ∀ w : Word, w.localized → ∀ f : 𝓢(ℝ,ℂ), (∀ t, star (f t) = f t) →
    ∀ L N : ℕ, ∃ j F : ℕ, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
      ∃ D > (0:ℝ), Estimate w f L N j F c C B D

variable {L N F G i j k : ℕ} {c C B D E h t : ℝ} {z : Pair}
    {m : Plane → ℝ} {a b : Pair → ℝ} {X Y : Op} {w : Word}
    {f : 𝓢(ℝ,ℂ)} {Q : Quantizer}

theorem Remainder.mono (r : InRange h) (hf : F ≤ G) (hd : D ≤ E)
    (p : Remainder m a b h L N F D X Y) : Remainder m a b h L N G E X Y := by
  obtain ⟨u,hu,hr⟩ := p
  refine ⟨u,?_,hr.trans (mul_le_mul_of_nonneg_right hd (pow_nonneg r.1.le _))⟩
  intro i hi
  obtain ⟨hs,hk,he⟩ := hu i hi
  refine ⟨hs,hk,?_⟩
  intro k hN z
  obtain ⟨n,v,d,hw,hv,ht⟩ := he k hN z
  exact ⟨n,v,d,fun i => ⟨(hw i).1.trans hf,(hw i).2⟩,hv.trans hd,ht⟩

theorem Estimate.mono (p : Estimate w f L N j F c C B D)
    (hj : j ≤ i) (hf : F ≤ G) (hd : D ≤ E) :
    Estimate w f L N i G c C B E := by
  intro ε r m hm J hJ hs a b ha ha' hb hb' ja jb
  have hv : Coefficient c C B j m :=
    ⟨hm.smooth,hm.values,fun n hl hu => hm.jets n hl (hu.trans hj)⟩
  exact Remainder.mono r hf hd (p ε r m hv J hJ hs a b ha ha' hb hb'
    (ja.lower hj le_rfl) (jb.lower hj le_rfl))

/-- First choose the finite seminorm and the number of factors for
all words. The error constant can subsequently depend on c,C,B. -/
theorem finite_estimates (p : LocalCalculus) (f : 𝓢(ℝ,ℂ)) (hf : ∀ t, star (f t) = f t)
    (L N : ℕ) (W : List Word) (hW : ∀ w ∈ W, Word.localized w) :
    ∃ j F : ℕ, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B → ∃ D > (0:ℝ),
      ∀ w ∈ W, Estimate w f L N j F c C B D := by
  induction W with
  | nil =>
    refine ⟨0,0,fun _ _ _ _ _ _ => ⟨1,one_pos,?_⟩⟩
    simp
  | cons w W ih =>
    obtain ⟨j,F,h₁⟩ := p w (hW w (by simp)) f hf L N
    obtain ⟨i,G,h₂⟩ := ih (fun v hv => hW v (List.mem_cons_of_mem _ hv))
    refine ⟨max j i,max F G,?_⟩
    intro c C B hc hC hB
    obtain ⟨D,hD,hv⟩ := h₁ c C B hc hC hB
    obtain ⟨E,hE,ht⟩ := h₂ c C B hc hC hB
    refine ⟨max D E,hD.trans_le (le_max_left _ _),?_⟩
    intro v hm
    rcases List.mem_cons.mp hm with rfl | he
    · exact hv.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    exact (ht _ he).mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

/-- Order zero product tree carrying an arbitrary list of differentiated
factors and all unused pure momentum derivatives. -/
theorem forest (d : List Leaf) (p : ℕ) (hp : (d.map momentum).sum ≤ p) :
    ∃ u : Tree, u.order = 0 ∧ Allocation u (d.map Leaf.space).sum p d := by
  induction d generalizing p with
  | nil => exact ⟨.scalar,rfl,.scalar p⟩
  | cons l d ih =>
    rw [List.map_cons,List.sum_cons] at hp
    obtain ⟨u,hu,h₁⟩ := ih (p-momentum l) (by omega)
    have h₂ : ∃ v : Tree, v.order = 0 ∧ Allocation v l.space (momentum l) [l] := by
      cases l with
      | field j => exact ⟨.field,rfl,by simpa [momentum,Leaf.space,Leaf.count] using (Allocation.field j)⟩
      | input r s => exact ⟨.input r,rfl,.input r s⟩
    obtain ⟨v,hv,h₂⟩ := h₂
    refine ⟨.compose 0 v u,by simp [Tree.order,hu,hv],?_⟩
    have ha := Allocation.compose (i:=l.space) (j:=(d.map Leaf.space).sum)
      (k:=momentum l) (l:=p-momentum l) (r:=0) h₂ h₁
    rw [Nat.add_sub_of_le (by omega : momentum l ≤ p)] at ha
    simpa only [List.map_cons,List.sum_cons,List.cons_append,List.nil_append] using ha

theorem allocate (d : List Leaf) (x p j : ℕ)
    (hx : (d.map Leaf.space).sum = x+j) (hp : (d.map momentum).sum ≤ p+j) :
    ∃ u : Tree, u.order = j ∧ u.leaves = d.length ∧ Allocation u x p d := by
  obtain ⟨v,hv,ha⟩ := forest d (p+j) hp
  rw [hx] at ha
  exact ⟨.dual j v,by simp [Tree.order,hv],ha.length.symm,Allocation.dual ha⟩

theorem derivatives (p : Derivatives (zoom h m) (a ∘ scalePhase h) (b ∘ scalePhase h)
    z j k F D t) : LocalTerms (fun _ => m) a b h z j k F D t := by
  obtain ⟨n,v,d,hv,hc,ht⟩ := p
  refine ⟨n,v,d,?_,hc,?_⟩
  · intro i
    obtain ⟨hl,x,p,hk,hx,hp⟩ := hv i
    obtain ⟨u,hu,he,ha⟩ := allocate (d i) x p j hx hp
    exact ⟨u,x,p,hu,he.trans_le hl,hk,ha⟩
  have he : ordinary (zoom h m) (a ∘ scalePhase h) (b ∘ scalePhase h) z =
      Leaf.amount (fun _ => m) a b h z := by
    funext l
    cases l with
    | field => rfl
    | input r s => cases r <;> rfl
  simpa only [size,he] using ht

theorem taylor (p : Left Q) (hh : 0 < h)
    (e : Remainder (zoom h m) (a ∘ scalePhase h) (b ∘ scalePhase h)
      (gap h) L N F D (transport hh X) (transport hh Y)) :
    Taylor (fun _ => m) a b h L N F D X Y := by
  obtain ⟨u,hu,hr⟩ := e
  let v := fun i => u i ∘ back h
  have he (i) : v i ∘ scalePhase h = u i := by
    funext z
    simp only [v,Function.comp_apply,back_scale hh]
  have hs (i) (hi : i < L) : ContDiff ℝ ∞ (v i) ∧ HasCompactSupport (v i) :=
    ⟨(hu i hi).1.comp (back h).contDiff,compact_back hh (hu i hi).2.1⟩
  refine ⟨v,?_,?_⟩
  · intro i hi
    refine ⟨(hs i hi).1,(hs i hi).2,?_⟩
    intro k hk z
    rw [he]
    exact derivatives ((hu i hi).2.2 k hk z)
  have heq : transport hh (∑ i ∈ Finset.range L, gap h^(i+2) • leftComplex h (v i)) =
      ∑ i ∈ Finset.range L, gap h^(i+2) • leftComplex (gap h) (u i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨hd,hk⟩ := hs i (Finset.mem_range.mp hi)
    rw [transport_smul,transport_complex p hh hd hk,he]
  rw [← StarAlgEquiv.norm_map (transport hh),map_sub,map_add,heq]
  exact hr

#print axioms Remainder.mono
#print axioms Estimate.mono
#print axioms finite_estimates
#print axioms forest
#print axioms allocate
#print axioms derivatives
#print axioms taylor
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean
end
