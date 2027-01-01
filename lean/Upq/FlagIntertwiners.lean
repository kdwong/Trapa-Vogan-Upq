import Upq.Aq.AllPrincipal
import Upq.ConePicture
import Upq.ConnectedForm
import Upq.NormalizedCharacter
import Upq.Aq.PrincipalFamily
import Upq.Aq.PositiveSystems

/-! # The compact picture and the elementary intertwining operators -/

noncomputable section
open ClassicalFPP
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Angular.Weight n} {A : Order n}

namespace Picture
open Angular.Order ClassicalFPP.RationalComodule
open scoped TensorProduct

variable (C : Picture G T γ)

open Aq.Pf.Isotropic
/-- Real parabolic induction at all real parameters on the common
compact space. Evaluation at the identity and the inner product are fixed. -/
structure CompactModel (a : Axes p n) (P : InductionSpace G T) : Prop where
  compact : a.CompactInduction (G.units T) γ C.ev
  averaged : C.Averaged
  hc : ∀ ν σ, (P.member (ordered ν σ)).IsHarishChandra
  normalized : ∀ ν σ, Fibre.Map σ (Axial.units a G (P.member (ordered ν σ)))
    (lineAction (p-n) σ γ ν) C.ev
  opposite : ∀ ν σ Z x y, C.metric (P.lie (ordered ν σ) Z x) y =
    C.metric x (-(P.lie (ordered (-ν) σ) (G.context.conjugation.lie Z) y))

namespace CompactModel
variable {C} {a : Axes p n} {P : InductionSpace G T} (h : C.CompactModel a P)

include h in
theorem differential (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    a.Differential (G.units (P.member (ordered ν σ))) γ ν σ C.ev :=
  differential_of_covariant (h.normalized ν σ)

include h in
theorem metric : ∀ k x y, C.metric (atPoint (G.context.conjugation.coordinate.point k).ofConv
    T.coaction x) (atPoint k.ofConv T.coaction y) = C.metric x y := by
  let M := P.member (ordered 0 1)
  have he (Z x y) : C.metric (M.action Z x) y =
      C.metric x (-(M.action (G.context.conjugation.lie Z) y)) := by
    have hh := h.opposite 0 1 Z x y
    rw [neg_zero] at hh
    exact hh
  have hc : M.coaction = T.coaction := P.coaction _
  rw [← hc]
  exact (Aq.ConnectedPair.form (Aq.CompactProduct.connectedPair G)
    G.context.conjugation M C.metric h.averaged.symm he).compactInvariant

def induced (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    G.Flag (P.member (ordered ν σ)) γ ν σ :=
  ⟨a,C.ev,h.hc ν σ,P.compact _ h.compact,h.differential ν σ⟩

include h in
theorem cone (s : Signed n) (i : Fin n) (t : ℝ) (ht : 0 ≤ t)
    (hp : (indices (s ++ [(i,t)])).Perm (List.finRange n)) :
    ∃ J : Module.End ℂ T.V, (∀ Z x, J (P.lie (s ++ [(i,t)]) Z x) =
      P.lie (s ++ [(i,-t)]) Z (J x)) ∧ ConeAction G T J (γ i) t := by
  have hr : C.Realizes a P := fun ν σ ↦ ⟨h.induced ν σ,rfl,rfl⟩
  exact hr.reflection h.averaged h.opposite s i t ht hp

include h in
theorem plane (s r : Signed n) (i j : Fin n) (x y : ℝ) (c : Crossing n) :
    (c.i = i ∧ c.j = j ∨ c.i = j ∧ c.j = i) → c.x = x-y → c.i ≠ c.j → 0 ≤ c.x →
    (indices (s ++ (i,x)::(j,y)::r)).Perm (List.finRange n) →
    ∃ J : Module.End ℂ T.V, (∀ Z v, J (P.lie (s ++ (i,x)::(j,y)::r) Z v) =
      P.lie (s ++ (j,y)::(i,x)::r) Z (J v)) ∧ C.IntegralAction J c := by
  intro hl hx _ ht hp
  have hr : C.Realizes a P := fun ν σ ↦ ⟨h.induced ν σ,rfl,rfl⟩
  exact hr.exchange c hl hx ht hp

include h in
theorem reciprocity (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (P.picture (ordered ν σ) C).Reciprocity :=
  Picture.reciprocity (h.hc ν σ) (P.compact _ h.compact) (P.averaged _ h.averaged)

include h in
theorem family (A : Order n) : (P.picture A.start C).Family A P.actions := by
  have perm : (indices A.start).Perm (List.finRange n) := index_perm A.ν A.σ
  have carries (s t : Signed n) {J : Module.End ℂ T.V}
      (hJ : ∀ Z x, J (P.lie s Z x) = P.lie t Z (J x)) :
      Carries G (P.member A.start) P.actions s t J := by
    have hj := P.carries s t hJ
    refine ⟨hJ,fun k x ↦ ?_,?_⟩
    · rw [P.coaction]
      exact hj.compact k x
    · rintro ⟨⟨i,j⟩,he⟩ v
      change J (G.units (P.member A.start) i j v) = G.units (P.member A.start) i j (J v)
      rw [P.diagonal A.start i j he]
      exact hj.units ⟨(i,j),he⟩ v
  refine ⟨fun _ ↦ rfl,h.opposite A.ν A.σ,?_,?_,?_⟩
  · intro k x y
    rw [P.coaction]
    exact h.metric k x y
  · intro s i t ht hs
    obtain ⟨J,hJ,u,hu,hv⟩ := h.cone s i t ht (hs.symm.trans perm)
    refine ⟨J,carries _ _ hJ,u,hu,fun v hf ↦ hv v fun i j ↦ ?_⟩
    rw [← P.diagonal A.start (.inl i) (.inl j) rfl]
    exact hf i j
  · intro s r i j x y c hl hx hn hp hσ
    obtain ⟨J,hJ,u,hu,he⟩ := h.plane s r i j x y c hl hx hn hp (hσ.symm.trans perm)
    refine ⟨J,carries _ _ hJ,u,hu.coefficients,fun L hL S v hs ↦
      he L hL S v ⟨(P.lower _).mp hs.1,hs.2⟩⟩

end CompactModel
end Picture

open Aq.Pf.Isotropic

/-- Existence and the Harish–Chandra property for normalized induction
of an individual character of a minimal real parabolic. -/
theorem External.minimalInduction (G : UnitaryPair p n) (hp : n ≤ p)
    (γ : Angular.Weight n) (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∃ (M : Representations.{0} G.pair) (a : Axes p n), M.IsHarishChandra ∧
      Nonempty (Induced a σ (Fibre.differential σ (fun i ↦ complexCharacter (γ i,ν i))
        (Space.unitType (p-n))) M) := by
  obtain ⟨S⟩ := External.weakStandards G
  obtain ⟨M,hm,a,H⟩ := InitialLines.realize S hp γ ν σ
  refine ⟨M,a,hm,?_⟩
  rwa [Fibre.differential_principal]

theorem External.principal_induction (G : UnitaryPair p n) (hp : n ≤ p)
    (γ : Angular.Weight n) (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∃ M : Representations.{0} G.pair, M.IsHarishChandra ∧ Principal G M γ ν σ := by
  obtain ⟨M,a,hm,H⟩ := External.minimalInduction G hp γ ν σ
  rw [Fibre.differential_principal] at H
  exact ⟨M,hm,a,H⟩

/-- The compact space, its evaluation, and the Haar pairing are
simultaneous for all real characters and all orders. -/
theorem External.compactModel (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n) :
    ∃ (T : Representations.{0} G.pair) (a : Axes p n) (C : Picture G T γ)
      (P : Picture.InductionSpace G T), C.CompactModel a P := by
  obtain ⟨M,hm,a,⟨H⟩⟩ := External.principal_induction G hp γ 0 1
  have hr (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
      ∃ N : Representations.{0} G.pair, N.IsHarishChandra ∧
        Nonempty (Induced a σ (lineAction (p-n) σ γ ν) N) := by
    obtain ⟨N,hn,_,⟨J⟩⟩ := External.principal_induction G hp γ ν σ
    exact ⟨N,hn,J.change a⟩
  obtain ⟨P,hp,hn⟩ := H.family hm hr
  exact ⟨M,a,H.picture,P,H.compact_line,H.averaged,hp,hn,H.family_opposite P hn⟩

theorem External.flag (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n) (ν : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ∃ T : Representations.{0} G.pair, Nonempty (G.Flag T γ ν σ) := by
  obtain ⟨_,_,_,_,h⟩ := External.compactModel G hp γ
  exact ⟨_,⟨h.induced ν σ⟩⟩

def UnitaryPair.Flag.HasPicture (F : G.Flag T γ A.ν A.σ) : Prop :=
  ∃ C : Picture G T γ, C.ev = F.ev ∧ C.Reciprocity ∧
    ∃ π : Picture.Actions G T, C.Family A π

theorem External.flagIntertwiners (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n)
    (A : Order n) : ∃ (T : Representations.{0} G.pair) (F : G.Flag T γ A.ν A.σ),
      F.HasPicture (A := A) := by
  obtain ⟨T,a,C,P,h⟩ := External.compactModel G hp γ
  exact ⟨_,h.induced A.ν A.σ,P.picture A.start C,rfl,h.reciprocity _ _,_,h.family A⟩

theorem Picture.occurs {C : Picture G T γ} (hc : C.Reciprocity) (ht : T.IsHarishChandra)
    (h : Antitone γ) : G.Occurs T (dominantLower p h) := by
  rw [G.occurs_iff_positive T ht,G.mult_eq T ht,Picture.line hc ht h]
  exact Nat.one_pos

end Upq
