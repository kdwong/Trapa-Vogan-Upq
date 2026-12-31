import Upq.Aq.LeviReorder
import Upq.Aq.BlattnerCoefficient

/-! # From the generalized Blattner formula to the compact Euler character -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine
open WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q}

/-- The generalized Blattner formula for a finite-dimensional Levi
representation. The list of weights is taken in an eigenbasis for the
diagonal torus. The alternating sum is centered in the induction degree. -/
def FiniteBlattner (G : UnitaryPair p q) : Prop :=
  ∀ {J : Columns}, Signature J p q → ∀ (P : Parabolic G J)
    (Z : Representations.{0} P.pair) (A : Virtual G),
    EulerClass G (fun j ↦ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
      P.N.degree A →
    ∀ {s : Type} [Fintype s] (b : Module.Basis s ℂ Z.V) (w : s → Fin (p+q) → ℤ),
      (∀ i j, Z.action (P.diagonal i) (b j) = (w j i:ℂ) • b j) →
    ∀ {α : Type} [Fintype α] [DecidableEq α] (R : α ⊕ Fin q ≃ Fin (p+q))
      (C : α → ℤ) (B : Fin q → ℤ) (e : α ≃ Fin p),
      (∀ i, ((P.layout.block (R (.inl i))).val : ℤ) = C i) →
      (∀ j, ((P.layout.block (R (.inr j))).val : ℤ) = B j) →
      enum C = opens 0 J → enum B = closes 0 J →
      (∀ i j, e i ≤ e j → C i ≤ C j) → Monotone B →
      ∀ u : α → ℤ, decreasing e u → ∀ E : Multiset ℤ, E.card = q →
        blattnerCoefficient C B e u E (character (enum (parts R ∘ w))) =
          (sizeWeyl J : ℂ) * (mult G (enum u) E A : ℂ)

set_option maxHeartbeats 700000 in
/-- Sorting the restored entries, taking the Levi representation of
that highest weight and applying its Weyl character formula recover the
coefficient identity for every regular Euler class. -/
theorem FiniteBlattner.formula (H : FiniteBlattner G) (M : EulerOperation G) :
    BlattnerFormula G M.extend := by
  refine ⟨?_⟩
  intro J hs α β _ _ _ _ R v hu hd ha hn e he
  let c := Prod.fst ∘ v
  let r := priority R e
  have hsum : enum c = opens 0 J + closes 0 J := by
    rw [← enum_comp R c,enum_sum]
    exact congrArg₂ (· + ·) hu hd
  have hr := priority_chamber R e c
  obtain ⟨P,⟨K⟩⟩ := M.character hs c r hsum hr
  obtain ⟨π,hp,hx⟩ := reorder v K.e r hr hn
  obtain ⟨Z,hZ,hχ,_⟩ := basis_representation P K.e K.order hr hx
  have hv : (fun i ↦ (c i,(Prod.snd ∘ v ∘ π) i)) = v ∘ π := by
    funext i
    exact Prod.ext (hp i).symm rfl
  have ht := K.value Z hZ
  rw [hχ,onChamber_numerator c hr _ hx,hv,enum_comp] at ht
  obtain ⟨f,hf⟩ := P.diagonal_torus
  obtain ⟨s,b,w,hw⟩ := torus_basis Z P.diagonal f id hf
  have : Finite s := Module.Finite.finite_basis b
  let := Fintype.ofFinite s
  let t := fun j ↦ w j ∘ K.e
  refine ⟨π,enum (parts R ∘ t),weyl_basis v R e P K.e Z b t (fun i ↦ hw (K.e i))
    K.order ha he π hp hχ,?_⟩
  rw [EulerOperation.extend,if_pos hn]
  exact H hs P Z _ ht b w hw (R.trans K.e) _ _ e
    (fun i ↦ K.order (R (.inl i))) (fun j ↦ K.order (R (.inr j))) hu hd he ha

end Upq.Aq.Pf.Refine
end
