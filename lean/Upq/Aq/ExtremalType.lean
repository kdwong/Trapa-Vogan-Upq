import Upq.Aq.HighestCochain
import Upq.Aq.CentralDegree
import Upq.Aq.ExactInduction

/-! # An extremal compact type in the induced module -/

noncomputable section
open ClassicalFPP ClassicalFPP.LieCochain CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.Parabolic
open Rows Representations
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q} (P : Parabolic G J)
  {Z : Representations.{0} P.pair} {μ : Dominant p q}

theorem extremal (hi : Z.IsIrreducible)
    {T : Representations.{0} (Rows.pair G)} [FiniteDimensional ℂ T.V]
    {H : P.compactLevi} {R : P.compactLevi → Prop}
    (hp : R H) (hs : Highest.Spanning H R) (hc : R (P.central slope))
    (χ : P.compactLevi → ℂ) {u : T.V} {v : Z.V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hT : GradeBound (T.action (P.central slope).val) (χ (P.central slope)).re)
    (ht : ∀ x, R x → T.action x.val u = χ x • u)
    (hz : ∀ x, R x → P.normalized Z (P.inLevi x) v =
      (P.compactTrace (G.coords.lie x.val.val).diag + χ x) • v) :
    Nontrivial (T ⟶ G.pair.compactRestrictionFunctor.obj (P.induce.obj Z)) := by
  obtain ⟨a,ha,hvol⟩ := P.compactVolume
  obtain ⟨σ,hσ,he⟩ := P.lift_exists Z
  have hn : σ v ≠ 0 := fun h ↦ hv ((hσ v).symm.trans ((congrArg _ h).trans (map_zero _)))
  have h := hz _ hc
  change P.normalized Z (P.centralLevi slope) v =
    (P.compactTrace (G.coords.lie (P.centralUpper slope).val).diag + χ (P.central slope)) • v at h
  rw [P.central_matrix,Matrix.diag_diagonal] at h
  refine P.in_highest_degree (P.N.normalizedCoinductionFunctor.obj Z) T _ a u (σ v)
    ha hu hn hp hs (fun x hx ↦ ⟨_,_,hvol x,ht x hx,?_⟩) (P.central_degree (P.N.normalizedCoinductionFunctor.obj Z)
      (c := χ (P.central slope)) (P.central_bound hi hv h) T hT)
  refine (he (P.inLevi x) _).trans ?_
  exact (congrArg σ (hz x hx)).trans (map_smul σ _ _)

theorem occurrence {X : Representations.{0} G.pair}
    (ht : Nontrivial ((G.rep μ).tangentObject G.pair ⟶ G.pair.compactRestrictionFunctor.obj X)) :
    G.Occurs X μ := by
  let τ := G.rep μ
  obtain ⟨f,hf⟩ := exists_ne (0 : τ.tangentObject G.pair ⟶ G.pair.compactRestrictionFunctor.obj X)
  let F : (Fin τ.dim → ℂ) →ₗ[ℂ] X.V := linearMap f
  have hn : F ≠ 0 := fun h ↦ hf (hom_ext (h.trans (linearMap_zero (τ.tangentObject G.pair) (G.pair.compactRestrictionFunctor.obj X)).symm))
  let := τ.action
  let := X.coaction
  refine ⟨⟨F,?_⟩,hn⟩
  have hc := (morphism_intertwines f).2
  have he : (τ.tangentObject G.pair).coact = τ.action.coact :=
    congrArg (fun r : RationalRepresentation G.A₀ (Fin τ.dim → ℂ) ↦ r.coact)
      (τ.tangentObject_coaction G.pair)
  unfold GKCoordinates.compactRestrictionFunctor at hc
  rw [he,restrictLieFunctor_coact] at hc
  exact hc.symm

end Upq.Aq.Parabolic
end
