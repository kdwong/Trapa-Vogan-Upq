import Upq.OrderedLists
import Upq.ExchangeIntertwiner
import Upq.PlaneNormalization

/-! # Adjacent exchanges in the common compact realization -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq
open Angular Angular.Transposition
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Angular.Weight n}

namespace Picture
open Angular.Order ClassicalFPP.RationalComodule

variable (C : Picture G T γ)

def IntegralAction (J : Module.End ℂ T.V) (c : Crossing n) : Prop :=
  ∃ u : ℕ → ℂ, PlaneLimit (Space.diff γ c.i c.j) c.x u ∧
    ∀ (L : Space n), L.Rational → ∀ S x, C.Represents S x →
      ∀ l, L.String γ c.i c.j l x → ∀ v, C.ev (J (S v)) = u l * C.ev (S v)

variable {a : Axes p n} {P : InductionSpace G T}

/-- A common compact picture together with its values and derivatives
at the identity. -/
def Realizes (a : Axes p n) (P : InductionSpace G T) : Prop :=
  ∀ ν σ, ∃ F : G.Flag (P.member (ordered ν σ)) γ ν σ, F.a = a ∧ F.ev = C.ev

theorem Realizes.exchange {C : Picture G T γ} (h : C.Realizes a P)
    {s r : Signed n} {i j : Fin n} {x y : ℝ} (c : Crossing n)
    (hl : c.i = i ∧ c.j = j ∨ c.i = j ∧ c.j = i) (hx : c.x = x-y) (ht : 0 ≤ c.x)
    (hp : (indices (s ++ (i,x)::(j,y)::r)).Perm (List.finRange n)) :
    ∃ J : Module.End ℂ T.V, (∀ Z v, J (P.lie (s ++ (i,x)::(j,y)::r) Z v) =
      P.lie (s ++ (j,y)::(i,x)::r) Z (J v)) ∧ C.IntegralAction J c := by
  obtain ⟨ν,σ,τ,ha,hx',hy',hs,hr⟩ := ordered_pair hp
  obtain ⟨F,ha₁,hf⟩ := h ν σ
  obtain ⟨H,ha₂,hh⟩ := h ν τ
  have hd : c.x = ν i - ν j := by rw [hx,hx',hy']
  obtain ⟨φ,hφ⟩ := adjacent (F := F) (H := H) (ha₁.trans ha₂.symm) ha
    (sub_nonneg.mp (hd ▸ ht))
  have hv : OnStrings F H c.i c.j c.x φ := by
    rw [hd]
    rcases hl with h|h <;> rw [h.1,h.2]
    · exact hφ
    exact hφ.swap
  let J := Representations.linearMap φ
  refine ⟨J,?_,_,PlaneLimit.normalized (Space.diff γ c.i c.j) ht,?_⟩
  · intro Z v
    rw [← hs,← hr]
    exact (Representations.morphism_intertwines φ).1 Z v
  intro L hL S w hw l hwl v
  have he := hv L hL S ((P.lower _).mpr hw.1) w (by rw [hf]; exact hw.2.2) l hwl v
  rw [hh,hf] at he
  exact he

end Picture
end Upq
end
