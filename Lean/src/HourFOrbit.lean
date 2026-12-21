import HourFSources

/-! Frequency-dependent visit words. For each step all copies of the
same local profile are tested, including the reference patch used in
the next step. This keeps the arbitrary relabellings in StripInputs. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {r p i j a b : ℕ} {h : LensData r p} {F : ℝ → DiskOp}
    {A : Op ℂ LocalOp} {q : Bool → Slice ℂ} {lee : LeeFlow (Phase ℂ)}
    {B : ℂ → ℂ} {rev : Bool} {c l : ℝ} {N k t : ℕ → ℝ}
    {u v w : ℕ → Waves area} {y : ℕ → GlobalWave}

abbrev fieldSeq (h : LensData r p) (F : ℝ → DiskOp) (k : ℕ → ℝ) (u : ℕ → Waves area) :=
  respond (medium h) (operators F k) u

theorem Optics.field_bound (o : Optics F A lee B) (d : Mesh N k)
    (h : LensData r p) (hu : Moderate (scale k) u) :
    Moderate (scale k) (fieldSeq h F k u) := by
  refine hu.act (R:=fun m => R (medium h) (F (k m))) d.pos (d:=1)
    (by norm_num : (0:ℝ) ≤ 93) ?_
  intro m
  rw [pow_one]
  exact (background_eq (medium h) (disk_margin h).1 (disk_margin h).2.1
    (d.pos m) (d.upper m) (o.free _ (d.large m)).2).2

theorem Optics.field_weak (o : Optics F A lee B) (d : Mesh N k) (h : LensData r p)
    (u : ℕ → Waves area) (m : ℕ) :
    Weak insertTest (freeDifferential (scale k m)) (baseOp area coordinates (medium h))
      (fieldSeq h F k u m) (u m) :=
  background_weak (medium h) (disk_margin h).1 (disk_margin h).2.1
    (d.pos m) (d.upper m) (o.free _ (d.large m)).2 o.fundamental
    (o.free _ (d.large m)).1 (u m)

theorem Source.response_rays (S : Source h A (scale k) rev l i u)
    (o : Optics F A lee B) (d : Mesh N k) (s : Aperture h q rev c l) :
    Rays h A (scale k) rev l (fieldSeq h F k u) := by
  obtain ⟨K,hK,_⟩ := profile_mask nearDiagonal
  intro x hx hd hzone
  obtain ⟨hc,hh,_⟩ := oriented (medium h) lee (disk_margin h).1 (disk_margin h).2.1
    d.pos d.upper d.zero d.anti hK radius_le (o.test K hK) o.zero o.principle
    o.outgoing o.fundamental (F:=operators F k) (fun m => (o.free _ (d.large m)).1)
    (fun m => (o.free _ (d.large m)).2) s.chan (orient_abs rev) s.lower
    (S.shaded s) S.bound (S.cone s) hd hzone hx
  exact ⟨hc,hh⟩

theorem Source.clear (S : Source h A (scale k) rev l i u)
    (o : Optics F A lee B) (d : Mesh N k) (s : Aperture h q rev c l)
    {x : ℂ × ℂ} (hz : plateau h x.1)
    (hsep : ∀ z ∈ tsupport (disk_pieces h i).χ,
      orient rev * inner ℝ east x.1 < orient rev * inner ℝ east z) :
    x ∉ WF A (scale k) (fieldSeq h F k u) := by
  obtain ⟨K,hK,_⟩ := profile_mask nearDiagonal
  exact upstream (medium h) lee (disk_margin h).1 (disk_margin h).2.1
    d.pos d.upper d.zero d.anti hK radius_le (o.test K hK) o.zero o.principle
    o.outgoing o.fundamental (F:=operators F k) (fun m => (o.free _ (d.large m)).1)
    (fun m => (o.free _ (d.large m)).2) s.chan (orient_abs rev) s.lower
    (S.shaded s) S.bound (S.cone s) (compact_axis h hz) hz
    (fun y hy hd => hsep y.1 (S.rays y hy hd).1)

theorem Source.earlier (S : Source h A (scale k) rev l i u)
    (o : Optics F A lee B) (d : Mesh N k) (s : Aperture h q rev c l)
    (hrev : ¬ follows rev i j) :
    Negligible (scale k) (emit (disk_pieces h j) N (fieldSeq h F k u)) := by
  obtain ⟨K,hK,_⟩ := profile_mask nearDiagonal
  have hpair : ReversedPair east (orient rev) (disk_pieces h i) (disk_pieces h j) := by
    cases rev with
    | false => exact (disk_separated h i j (lt_of_not_ge hrev)).1
    | true => exact (disk_separated h j i (lt_of_not_ge hrev)).2
  obtain ⟨a,hl,hr⟩ := hpair
  have hside (m : ℕ) : ∀ᵐ z ∂area, orient rev * inner ℝ east (coordinates z) < a →
      u m z = 0 := by
    filter_upwards [S.support m] with z hz
    exact fun ha => hz (fun hp => ha.not_ge (hl _ hp))
  exact earlier_patch (medium h) lee (disk_margin h).1 (disk_margin h).2.1
    d.pos d.upper d.zero d.anti hK radius_le (o.test K hK) o.zero o.principle
    o.outgoing o.fundamental (F:=operators F k) (fun m => (o.free _ (d.large m)).1)
    (fun m => (o.free _ (d.large m)).2) s.chan (orient_abs rev) s.lower
    (S.shaded s) S.bound (S.cone s) o.loc o.interior o.green o.plancherel hside
    (disk_pieces h j) N (fun x hx =>
      ⟨(s.inside j _ hx).1,tube_plateau h (s.inside j _ hx).2,hr x hx⟩)

abbrev placed (r i : ℕ) (y : ℕ → GlobalWave) := fun m => liftPatch (spacing r) i (y m)
def Copies (h : LensData r p) (A : Op ℂ LocalOp) (t : ℕ → ℝ)
    (rev : Bool) (l : ℝ) (y : ℕ → GlobalWave) : Prop :=
  ∀ i < 2^r, Source h A t rev l i (placed r i y)

theorem Copies.trace (H : Copies h A (scale k) rev l y) (o : Optics F A lee B)
    (d : Mesh N k) (s : Aperture h q rev c l) (hi : i < 2^r) (hj : j < 2^r) :
    Copies h A (scale k) rev l (fun m => traceAt r (panels h (N m)) (R (medium h) (F (k m)))
      i (y m) j) := by
  intro b hb
  exact source_from_trace d o.loc s hj hb (o.field_bound d h (H i hi).bound)
    ((H i hi).response_rays o d s)

theorem Copies.phase (H : Copies h A (scale k) rev l y) (z : ℕ → ℂ) (hz : ∀ m, ‖z m‖ = 1) :
    Copies h A (scale k) rev l (fun m => z m • y m) := by
  intro i hi
  have he : placed r i (fun m => z m • y m) = fun m => z m • placed r i y m := by
    funext m
    exact map_smul (liftPatch (spacing r) i) (z m) (y m)
  rw [he]
  exact (H i hi).phase z hz

theorem Copies.choice {x z : ℕ → GlobalWave} (H : Copies h A (scale k) rev l y)
    (G : Copies h A (scale k) rev l x) (d : Mesh N k) (hL : Localization A)
    (hz : ∀ m, z m = y m ∨ z m = x m) : Copies h A (scale k) rev l z := by
  intro i hi
  apply (H i hi).choice (G i hi) d hL
  intro m
  exact (hz m).imp (congrArg (liftPatch (spacing r) i)) (congrArg (liftPatch (spacing r) i))

theorem Copies.start (o : Optics F A lee B) (d : Mesh N k) (s : Aperture h q rev c l)
    (θ : ℕ → Angle) :
    Copies h A (scale k) rev l (fun m => incoming r (spacing r) (panels h (N m))
      (projected (medium h) A (q rev) (F (k m)) (scale k m) (θ m)) 0) := by
  obtain ⟨hm,hd⟩ := projected_input (medium h) lee (disk_margin h).1 (disk_margin h).2.1
    d.pos d.upper (F:=operators F k) (fun m => (o.free _ (d.large m)).2) d.anti d.zero
    o.zero o.principle o.loc o.pseudo o.normal o.fundamental
    (fun m => (o.free _ (d.large m)).1) θ (q rev) s.regular s.compact
    (d:=north) (a:=-(1/4)) (b:=1/4) (w:=height h) s.cone
  intro b hb
  exact source_from_trace d o.loc s (by positivity : 0 < 2^r) hb hm hd

theorem orbit_split {X : Type} {seed x : X} {D J : X → X} {n m : ℕ}
    (hn : m ≤ n+1) (hx : Orbit seed D J m x) :
    ∃ y, (∃ j ≤ n, Orbit seed D J j y) ∧ (x = seed ∨ x = D y ∨ x = J y) := by
  cases hx with
  | initial => exact ⟨seed,⟨0,Nat.zero_le _,.initial⟩,Or.inl rfl⟩
  | stay h => exact ⟨_,⟨_,Nat.le_of_succ_le_succ hn,h⟩,Or.inr (Or.inl rfl)⟩
  | jump h => exact ⟨_,⟨_,Nat.le_of_succ_le_succ hn,h⟩,Or.inr (Or.inr rfl)⟩

theorem orbit_choices {seed : ℕ → GlobalWave} {D J : ℕ → GlobalWave → GlobalWave}
    (d : Mesh N k) (hL : Localization A)
    (hs : Copies h A (scale k) rev l seed)
    (hD : ∀ y, Copies h A (scale k) rev l y →
      Copies h A (scale k) rev l (fun m => D m (y m)))
    (hJ : ∀ y, Copies h A (scale k) rev l y →
      Copies h A (scale k) rev l (fun m => J m (y m)))
    (n : ℕ) (hy : ∀ m, ∃ j ≤ n, Orbit (seed m) (D m) (J m) j (y m)) :
    Copies h A (scale k) rev l y := by
  induction n generalizing y with
  | zero =>
    have he : y = seed := by
      funext m
      obtain ⟨j,hj,ho⟩ := hy m
      have he := Nat.eq_zero_of_le_zero hj
      subst j
      generalize y m = v at ho ⊢
      cases ho
      rfl
    rw [he]
    exact hs
  | succ n ih =>
    have H (m : ℕ) : ∃ z, (∃ j ≤ n, Orbit (seed m) (D m) (J m) j z) ∧
        (y m = seed m ∨ y m = D m z ∨ y m = J m z) := by
      obtain ⟨j,hj,ho⟩ := hy m
      exact orbit_split hj ho
    choose z hz hw using H
    have hc := ih hz
    let u := fun m => if y m = D m (z m) then D m (z m) else J m (z m)
    have hu : Copies h A (scale k) rev l u := by
      apply (hD z hc).choice (hJ z hc) d hL
      intro m
      unfold u
      split <;> simp
    apply hs.choice hu d hL
    intro m
    rcases hw m with he|he|he
    · exact Or.inl he
    · exact Or.inr (by simp [u,he])
    · exact Or.inr (by unfold u; split <;> assumption)

set_option maxHeartbeats 3500000 in
theorem all_copies (o : Optics F A lee B) (d : Mesh N k) (s : Aperture h q rev c l)
    (hy : ∀ m, allSources h F A q rev (N m) (k m) (y m)) :
    Copies h A (scale k) rev l y := by
  have H (m : ℕ) : ∃ (θ : Angle) (n : ℕ), n < 2*r ∧
      reachable r (k m) (panels h (N m)) (R (medium h) (F (k m)))
        (projected (medium h) A (q rev) (F (k m)) (scale k m) θ) rev n (y m) := hy m
  choose θ n hn hw using H
  have hr : 0 < r := by have := hn 0; omega
  have h₀ : 0 < 2^r := by positivity
  have h₁ : 1 < 2^r := one_lt_pow₀ (by decide : (1:ℕ) < 2) hr.ne'
  let D := fun m => repeatVisit r (panels h (N m)) (R (medium h) (F (k m)))
  let J := fun m => newVisit r (k m) (panels h (N m)) (R (medium h) (F (k m))) rev
  refine orbit_choices (D:=D) (J:=J) d o.loc (Copies.start o d s θ) ?_ ?_ (2*r)
    (fun m => ⟨n m,(hn m).le,hw m⟩)
  · intro z hz
    exact hz.trace o d s h₀ h₀
  intro z hz
  have hphase (m : ℕ) : ‖(clock r (k m))⁻¹‖ = 1 := by rw [norm_inv,clock_unit,inv_one]
  unfold J newVisit
  cases rev with
  | false => exact (hz.trace o d s h₀ h₁).phase _ hphase
  | true => exact (hz.trace o d s h₁ h₀).phase _ hphase

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
