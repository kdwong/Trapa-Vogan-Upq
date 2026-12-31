import Upq.UpperSymbol
import Upq.Aq.RowProjection
import ClassicalFPP.CorestrictionTensor
import AlgebraicFPP.RationalLieComplement

/-! # Lemma 6.2. Irreducibility on the upper compact invariants -/

noncomputable section
open ClassicalFPP UniversalEnvelopingAlgebra
namespace Upq.UnitaryPair
open Kernel
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p n : ℕ} (G : UnitaryPair p n) (T : Representations.{0} G.pair)

section
open Aq Aq.RowProjection ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀
local notation "U" => UniversalEnvelopingAlgebra ℂ G.g

set_option maxHeartbeats 900000 in
include G in
/-- Restrict the adjoint coaction along the projection onto the upper factor.
A stable complement of the kernel provides the invariant representative. -/
theorem liftUpperAdjoint : Compact.LiftsUpperInvariants (ad (p := p) (q := n)) := by
  intro N hs u hu
  let f := mapRows true G (BialgHom.id ℂ (𝒜))
  let c := EnvelopingCoaction.comodule G.pair.adjoint G.algebraic.preservesBracket
  let := corestrictRationalComodule f.toCoalgHom c
  let := finiteTangent G.pair
  let e := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ G.coords.lie
  let A := (LieAlgebra.ad ℂ (UEA p n)).comp
    ((ι ℂ).comp (G.coords.lie.toLieHom.comp (Rows.compactLie G).incl))
  have gen (i j : Fin p) : A (Aq.Invariant.generator G i j) = ad (.inl i) (.inl j) := by
    change LieAlgebra.ad ℂ _ (ι ℂ (G.coords.lie (Aq.Invariant.generator G i j).val)) = _
    rw [Aq.RowProjection.matrix]
    rfl
  let M := N.comap e.toLinearMap
  have act (D : AlgebraicGroupLieAlgebra ℂ (𝒜)) (x : U) :
      e (lieAction U D x) = A (Aq.RowProjection.lie true G ((Rows.pair G).inclusion D)) (e x) := by
    have h := corestrict_coactComponent f.toCoalgHom c (tangentFunctional (𝒜) D) x
    rw [← coordinateTangentMap_functional f D] at h
    rw [lie_inclusion]
    let D' := coordinateTangentMap f D
    have he := h.trans (EnvelopingCoaction.differential_adjoint G.pair.adjoint
      G.algebraic.preservesBracket D' _ (G.algebraic.adjoint_differential D') x)
    rw [show lieAction U D x = _ from he, map_sub, map_mul, map_mul]
    dsimp [e]
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]
    rfl
  have upper (x : U) (hx : ∀ i j : Fin p, ad (.inl i) (.inl j) (e x) ∈ N)
      (D : AlgebraicGroupLieAlgebra ℂ (𝒜)) :
      lieAction U D x ∈ M := by
    change e _ ∈ N
    rw [act, formula]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,gen]
    exact N.sum_mem fun i _ ↦ N.sum_mem fun j _ ↦ N.smul_mem _ (hx i j)
  obtain ⟨S,hS,hst⟩ := ABPTV.lie_stable_complement G.algebraic.separates
    G.algebraic.linearReductivity (CompactProduct.connectedPair G) M
    (fun D x hx ↦ upper x (fun i j ↦ hs i j _ hx) D)
  obtain ⟨x,hx,y,hy,h⟩ := Submodule.mem_sup.mp
    (show e.symm u ∈ M ⊔ S by rw [hS.sup_eq_top]; trivial)
  have hz (D : AlgebraicGroupLieAlgebra ℂ (𝒜)) : lieAction U D y = 0 := by
    refine Submodule.disjoint_def.mp hS.disjoint _ ?_ (hst D y hy)
    have hv := upper (e.symm u) (by rw [e.apply_symm_apply]; exact hu) D
    rw [← h,map_add] at hv
    exact (M.add_mem_iff_right (upper x (fun i j ↦ hs i j _ hx) D)).mp hv
  refine ⟨e y,?_,?_⟩
  · intro i j
    obtain ⟨D,hD⟩ := Rows.full G (Aq.Invariant.generator G i j)
    have hv := act D y
    rw [hz,map_zero,hD,fixes,gen] at hv
    exact hv.symm
  · rw [← e.apply_symm_apply u,← h,map_add,add_sub_cancel_right]
    exact hx

end

/-- The upper compact invariant subspace of the algebraic module. -/
def upperInvariants : Submodule ℂ T.V where
  carrier := {x | FixedUpper (G.units T) x}
  zero_mem' a b := map_zero _
  add_mem' hx hy a b := by rw [map_add,hx a b,hy a b,add_zero]
  smul_mem' c _ hx a b := by rw [map_smul,hx a b,smul_zero]

theorem upper_irreducible (hi : T.IsIrreducible)
    {S : Submodule ℂ T.V} (hf : S ≤ G.upperInvariants T) (hn : S ≠ ⊥)
    (hs : CoefficientsStable (G.units T) S) :
    S = G.upperInvariants T := by
  let ρ := lift ℂ (G.coords.matrixAction T)
  have he : Kernel.units ρ = G.units T := by
    funext i j
    exact lift_ι_apply ℂ _ _
  obtain ⟨x,hx,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine le_antisymm hf ?_
  intro y hy
  obtain ⟨u,hu⟩ := Aq.CompactProduct.cyclic G hi x h₀ y
  have hu' : ρ u x = y := hu
  obtain ⟨d,hd⟩ := PBW.exhaustive u
  have hT : CoefficientsStable (Kernel.units ρ) S := by rw [he]; exact hs
  rw [← hu']
  apply PBW.fixed_mem_of_lift hT (fun v hv ↦ by rw [he]; exact hf hv) hx G.liftUpperAdjoint hd
  rw [he,hu']
  exact hy

end Upq.UnitaryPair
