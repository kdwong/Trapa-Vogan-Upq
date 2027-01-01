import Upq.Aq.PrincipalTransport
import Upq.OrderedLists

/-! # The principal series on a common compact space -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

open RationalComodule Representations
variable {a : Axes p n} {τ : Perm (Fin n)} {μ : Fin n → ℝ}
  (H : Induced a σ (lineAction (p-n) σ γ ν) M)
  (J : Induced a τ (lineAction (p-n) τ γ μ) N)

open Picture Angular.Order
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Parameters (n : ℕ) := (Fin n → ℝ) × Perm (Fin n)

def listOf (s : Parameters n) : Signed n := ordered s.1 s.2

theorem listOf_injective : Function.Injective (listOf (n := n)) := by
  rintro ⟨ν,σ⟩ ⟨μ,τ⟩ e
  change ordered ν σ = ordered μ τ at e
  refine Prod.ext (funext fun i ↦ (ordered_mem (σ := σ) (ν := ν) (x := μ i) (i := i)).mp ?_) ?_
  · rw [e]
    exact ordered_mem.mpr rfl
  have ht : σ.symm = τ.symm := by
    ext i
    rw [← ordered_pos ν σ i,e,ordered_pos]
  exact Equiv.symm_bijective.injective ht

namespace Induced

include H in
theorem family (hm : M.IsHarishChandra)
    (hr : ∀ μ τ, ∃ N : Representations.{0} G.pair, N.IsHarishChandra ∧
      Nonempty (Induced a τ (lineAction (p-n) τ γ μ) N)) :
    ∃ P : InductionSpace G M, (∀ μ τ, (P.member (ordered μ τ)).IsHarishChandra) ∧
      ∀ μ τ, Fibre.Map τ (Axial.units a G (P.member (ordered μ τ))) (lineAction (p-n) τ γ μ) H.ev := by
  have h (s : Parameters n) : ∃ d : Action M, ∀ i j, level s.2 i ≤ level s.2 j → ∀ v,
      H.ev (d.lie (Axial.root a G i j) v) = lineAction (p-n) s.2 γ s.1 i j (H.ev v) := by
    obtain ⟨N,hn,⟨J⟩⟩ := hr s.1 s.2
    exact H.action J hn
  choose d hd using h
  let D := Function.extend listOf d (fun _ ↦ d (0,1))
  let P : InductionSpace G M := ⟨fun s ↦ (D s).lie,fun s ↦ (D s).compatible⟩
  refine ⟨P,fun μ τ ↦ ((P.member (ordered μ τ)).isHarishChandra_iff).mpr
    ⟨(D _).finite,?_⟩,?_⟩
  · rw [P.coaction]
    exact M.admissible hm
  intro μ τ i j hij v
  change H.ev ((D (listOf (μ,τ))).lie _ v) = _
  rw [show D (listOf (μ,τ)) = d (μ,τ) from listOf_injective.extend_apply _ _ (μ,τ)]
  exact hd _ _ _ hij _

theorem same_coefficient (P : InductionSpace G M) (s : Signed n) (f : M.V →ₗ[ℂ] ℂ) :
    coefficient (P.member s) f = coefficient M f := by
  unfold coefficient
  rw [P.coaction]
  rfl

theorem same_pairing (P : InductionSpace G M) (s t : Signed n) (f : M.V →ₗ[ℂ] ℂ) :
    pairing (M := P.member s) (N := P.member t) f f = pairing (M := M) (N := M) f f := by
  unfold pairing
  rw [same_coefficient,same_coefficient]
  rfl

theorem family_opposite (P : InductionSpace G M)
    (hn : ∀ μ τ, Fibre.Map τ (Axial.units a G (P.member (ordered μ τ)))
      (lineAction (p-n) τ γ μ) H.ev)
    (μ : Fin n → ℝ) (τ : Perm (Fin n)) (Z : G.g) (x y : M.V) :
    H.picture.metric (P.lie (ordered μ τ) Z x) y =
      H.picture.metric x (-(P.lie (ordered (-μ) τ) (G.context.conjugation.lie Z) y)) := by
  have he := opposite (hn μ τ) (hn (-μ) τ) Z x y
  rw [same_pairing] at he
  exact he

end Induced

end Upq.Aq.Pf.Isotropic
end
