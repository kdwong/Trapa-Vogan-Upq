import Upq.Aq.TorusRestriction
import Upq.Aq.CompactNumerator

/-! # Normalized real induction in integral infinitesimal coordinates -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n : ℕ} {L E : Multiset ℤ}
variable {h : ℕ} {k r : ℤ} {f : ℤ → ℤ} {α β : Type} {G : UnitaryPair p q} {w : Column}

abbrev Principal (G : UnitaryPair p q) :=
  Order q → Column → ℤ → (ℤ → ℤ) → Virtual G

/-- Full real induction, with the fixed order of the isotropic flag.
The residual compact factor has highest weight f(x)-x for decreasing
x in the last string. The two restored coordinates on a complex
factor are f(u)+k, f(v)+k. -/
structure PrincipalFormulas (G : UnitaryPair p q) (H : Weyl q)
    (π : Projectors G) (R : Principal G) : Prop where
  /-- Exact normalized induction, its tensor identity and exterior Pieri. -/
  tensor : ∀ (A : Order q) (w : Column) (k : ℤ), w.s = 0 → q+w.r = p → w.low+k = (q:ℤ) →
    TensorLaw (fun m E ↦ π m E) (endpoints A.rows + w.entries) k (R A w k)
  /-- A simple quotient contributes at least once in the initial induction. -/
  quotient : ∀ {A : Order q} {w : Column} {k : ℤ}, w.s = 0 → q+w.r = p → w.low+k = (q:ℤ) →
    ∀ {M : Representations.{0} G.pair},
      G.Flag M (Angular.translate A.γ (originAt p q k)) A.ν A.σ →
      ∀ Z : G.SimpleQuotient M, singletonClass G ⟨Z.Y,Z.hc,Z.simple⟩ ≤ R A w k id
  /-- Compact Frobenius reciprocity restricted to a maximal torus of
  the stabilizer. Only necessity of the weight condition is used. -/
  restriction : ∀ {A : Order q} {w : Column} {k : ℤ} {f : ℤ → ℤ}, w.s = 0 → q+w.r = p → w.low+k = (q:ℤ) → Inflation f →
    ∀ L E, L.card = p → E.card = q → mult G L E (R A w k f) ≠ 0 →
      ∃ a b : Fin q → ℤ, CompactWeights.K p L (enum a + residual w f) ≠ 0 ∧ H.K E (enum b) ≠ 0 ∧
        ∀ i, a i + b i = angle (originAt p q k) f (A.row i)

namespace Isotropic
open CompactWeights

def angular (p : ℕ) (x : AllSlots q h → ℤ) (i : Fin q) :=
  x (.inl (.inl i)) + x (.inl (.inr i)) + 1 - p - q

def radial (x : AllSlots q h → ℤ) (i : Fin q) : ℝ :=
  ((x (.inl (.inl i)) - x (.inl (.inr i)) : ℤ) : ℝ) / 2

def remaining (p : ℕ) (x : AllSlots q h → ℤ) (j : Fin h) : ℤ :=
  x (.inr j) - ((p:ℤ)-1-j.val)

/-- The two isotropic lines have their own slots. The unpaired slots
are occupied by the residual compact type, in descending order. -/
def input (A : Order q) (w : Column) : AllSlots q w.r → ℤ :=
  Sum.elim (Sum.elim (fun i ↦ (A.row i).u) (fun i ↦ (A.row i).v)) (line w.high)

theorem input_entries (A : Order q) (hw : w.s = 0) :
    enum (input A w) = endpoints A.rows + w.entries := by
  rw [enum_sum,enum_sum,← enum_line hw,endpoints,Order.rows,
    Multiset.map_map,Multiset.map_map]
  rfl

theorem angular_eq (A : Order q) (w : Column) (p : ℕ) (k : ℤ) (f : ℤ → ℤ) (i : Fin q) :
    angular p (coords k f (input A w)) i = angle (originAt p q k) f (A.row i) := by
  simp only [angular,coords,input,Sum.elim_inl,Sum.elim_inr,angle,originAt]
  omega

theorem angular_id (A : Order q) (w : Column) (p : ℕ) (k : ℤ) :
    angular p (coords k id (input A w)) = Angular.translate A.γ (originAt p q k) :=
  funext fun i ↦ angular_eq A w p k id i

theorem radial_id (A : Order q) (w : Column) (k : ℤ) :
    radial (coords k id (input A w)) = A.ν := by
  funext i
  simp [radial,coords,input,Order.ν,Angular.Row.radius,Angular.Row.diameter]

theorem remaining_eq (A : Order q) (hw : w.s = 0) (hp : q+w.r = p)
    (hk : w.low+k = (q:ℤ)) (f : ℤ → ℤ) :
    remaining p (coords k f (input A w)) = residualEntry w f := by
  funext j
  simp only [remaining,coords,input,Sum.elim_inr,residualEntry,line,Column.high,Column.size]
  omega

theorem remaining_id (A : Order q) (hw : w.s = 0) (hp : q+w.r = p)
    (hk : w.low+k = (q:ℤ)) : remaining p (coords k id (input A w)) = 0 := by
  rw [remaining_eq _ hw hp hk]
  funext j
  simp [residualEntry]

section
variable {π : Projectors G}

/-- Normalized induction of arbitrary integral principal data.
The tensor formula is stated before selection of a generalized
infinitesimal character by an increasing change of coordinates. -/
structure Induction (G : UnitaryPair p q) (π : Projectors G) where
  ind : ∀ h : ℕ, Perm (Fin q) → (AllSlots q h → ℤ) → Virtual G
  /-- Exterior tensor product, exact induction and the compact Pieri rule. -/
  tensor : ∀ {h}, q+h = p → ∀ σ (x : AllSlots q h → ℤ), Antitone (remaining p x) →
    ∀ m E, π m E (ind h σ x) = ∑ b : AllSlots q h → Bool,
      if (∑ i, (b i).toNat) = m ∧ enum (raiseBy x b) = E ∧ Antitone (remaining p (raiseBy x b))
      then ind h σ (raiseBy x b) else 0
  /-- The class of a finite length module contains every simple quotient. -/
  quotient : ∀ {h}, q+h = p → ∀ σ (x : AllSlots q h → ℤ), remaining p x = 0 →
    ∀ {M : Representations.{0} G.pair}, G.Flag M (angular p x) (radial x) σ →
      ∀ Z : G.SimpleQuotient M, singletonClass G ⟨Z.Y,Z.hc,Z.simple⟩ ≤ ind h σ x
  /-- Compact Frobenius reciprocity, in the direction from an occurring
  type to a nonzero map onto the compact inducing datum. -/
  frobenius : ∀ {h} (hp : q+h = p) σ (x : AllSlots q h → ℤ), Antitone (remaining p x) →
    ∀ L E, L.card = p → E.card = q → mult G L E (ind h σ x) ≠ 0 →
      ∃ T, Covariant hp (angular p x) (typeOf p L) (typeOf q E)
        (typeOf h (enum (remaining p x))) T ∧ T ≠ 0

namespace Induction
variable (F : Induction G π)

def ordinary : Upq.Aq.Pf.Principal G := fun A w k f ↦ F.ind w.r A.σ (coords k f (input A w))

def value (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) :=
  if Antitone (remaining p x) then F.ind h σ x else 0

theorem reindex {α : Type} [Fintype α] [DecidableEq α] (hp : q+h = p)
    (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) (hx : Antitone (remaining p x))
    (e : α ≃ AllSlots q h) (m : ℕ) (E : Multiset ℤ) :
    π m E (F.ind h σ x) =
      ∑ b : α → Bool,
        if (∑ i, (b i).toNat) = m ∧ enum (raiseBy (x ∘ e) b) = E then
          F.value σ (raiseBy (x ∘ e) b ∘ e.symm) else 0 := by
  rw [F.tensor hp σ x hx]
  symm
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool))
  intro b
  let d := e.arrowCongr (Equiv.refl Bool) b
  have hm : (∑ i, (b i).toNat) = ∑ j, (d j).toNat :=
    (e.symm.sum_comp (fun i ↦ (b i).toNat)).symm
  have he : raiseBy (x ∘ e) b ∘ e.symm = raiseBy x d := by
    funext j
    simp [raiseBy,d]
  rw [hm,← enum_comp e.symm (raiseBy (x ∘ e) b),he,value]
  change _ = if (∑ i, (d i).toNat) = m ∧ enum (raiseBy x d) = E ∧
    Antitone (remaining p (raiseBy x d)) then F.ind h σ (raiseBy x d) else 0
  split_ifs <;> first | rfl | tauto

/-! ## Transport of the real induction identity along the labelled spectrum -/

theorem tensor_law (A : Order q) (hw : w.s = 0) (hp : q+w.r = p) (hk : w.low+k = (q:ℤ)) :
    TensorLaw (fun m E ↦ π m E) (endpoints A.rows + w.entries) k (F.ordinary A w k) := by
  intro x hx
  obtain ⟨e,rfl⟩ := enum_equiv ((input_entries A hw).trans hx.symm)
  refine ⟨fun y ↦ F.value A.σ (y ∘ e.symm),fun g hg ↦ ?_,fun f hf m E ↦ ?_⟩
  · have he : coords k g (input A w ∘ e) ∘ e.symm = coords k g (input A w) := by
      funext i
      simp [coords]
    dsimp only
    rw [he,value,if_pos]
    · rfl
    rw [remaining_eq A hw hp hk]
    exact residual_sorted w hg
  have hv : Antitone (remaining p (coords k f (input A w))) := by
    rw [remaining_eq A hw hp hk]
    exact residual_sorted w hf
  exact F.reindex hp A.σ _ hv e m E

theorem principal : PrincipalFormulas G (Contours.weyl q) π F.ordinary := by
  refine ⟨fun A _ _ hw hp hk ↦ F.tensor_law A hw hp hk,?_,?_⟩
  · intro A w k hw hp hk M h Z
    refine F.quotient hp A.σ _ (remaining_id A hw hp hk) ?_ Z
    rw [angular_id,radial_id]
    exact h
  intro A w k f hw hp hk hf L E hl he hm
  let x := coords k f (input A w)
  have hr : remaining p x = residualEntry w f := remaining_eq A hw hp hk f
  have hd : Antitone (remaining p x) := hr.symm ▸ residual_sorted w hf
  obtain ⟨T,hT,ht⟩ := F.frobenius hp A.σ x hd L E hl he hm
  have hs := CompactWeights.simple w.r (enum (remaining p x))
  rw [domRow.exact hd] at hs
  obtain ⟨a,b,ha,hb,hg⟩ := necessary hs hT ht
  rw [hr] at ha
  exact ⟨a,b,ha,hb,fun i ↦ (hg i).trans (angular_eq A w p k f i)⟩

end Induction
end

end Isotropic

end Upq.Aq.Pf

end
