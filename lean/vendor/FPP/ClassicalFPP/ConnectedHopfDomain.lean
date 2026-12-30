import ClassicalFPP.AugmentationIdealPowers
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType

noncomputable section

set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace
open ClassicalFPP.RationalComodule Langlands.AlgebraicGeometry
open MonObj MonoidalCategory CartesianMonoidalCategory

namespace ClassicalFPP

private theorem irreducibleSpace_of_closedPoint_homogeneity
    {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [JacobsonSpace X] [ConnectedSpace X]
    (htrans : ∀ x : X, IsClosed {x} → ∀ y : X, IsClosed {y} →
      ∃ e : X ≃ₜ X, e x = y) : IrreducibleSpace X := by
  classical
  let x₀ : X := Classical.choice inferInstance
  let Z := irreducibleComponent x₀
  have hZ : Z ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x₀
  obtain ⟨U, hU, hUne, hUZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  have hUirr : IsIrreducible U := ⟨hUne, hZ.1.2.open_subset hU hUZ⟩
  obtain ⟨q, hqU, hqclosed⟩ := nonempty_inter_closedPoints hUne hU.isLocallyClosed
  let good : Set X := ⋃ V : {V : Set X // IsOpen V ∧ IsIrreducible V}, V.1
  have hgood : IsOpen good := isOpen_iUnion fun V ↦ V.property.1
  have hclosed (p : X) (hp : IsClosed {p}) : p ∈ good := by
    obtain ⟨e, he⟩ := htrans q hqclosed p hp
    refine Set.mem_iUnion.mpr ⟨⟨e '' U, e.isOpenMap U hU,
      hUirr.image e e.continuous.continuousOn⟩, ?_⟩
    exact ⟨q, hqU, he⟩
  have hguniv : good = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    obtain ⟨p, hp, hpclosed⟩ := nonempty_inter_closedPoints
      (⟨x, hx⟩ : goodᶜ.Nonempty) hgood.isClosed_compl.isLocallyClosed
    exact hp (hclosed p hpclosed)
  have hopen (W : Set X) (hW : W ∈ irreducibleComponents X) : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hxgood : x ∈ good := by rw [hguniv]; trivial
    obtain ⟨V, hxV⟩ := Set.mem_iUnion.mp hxgood
    have hWcl : W ⊆ closure V.1 :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen hW.1.2 V.property.1 ⟨x, hx, hxV⟩).trans
        (closure_mono Set.inter_subset_right)
    have hclW : closure V.1 ⊆ W := hW.2 V.property.2.closure hWcl
    exact Filter.mem_of_superset (V.property.1.mem_nhds hxV) (subset_closure.trans hclW)
  have hZuniv : Z = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_of_mem_irreducibleComponents Z hZ, hopen Z hZ⟩ hZ.1.nonempty
  apply (irreducibleSpace_def X).mpr
  change IsIrreducible (Set.univ : Set X)
  rw [← hZuniv]
  exact hZ.1

/-- A connected Noetherian algebraic group over an algebraically closed field
is irreducible. The proof uses homogeneity of closed points and the existing
finite irreducible-component decomposition. -/
theorem irreducibleSpace_of_connected_groupScheme
    {K : Type u} [Field K] [IsAlgClosed K] {G : Scheme.{u}}
    (f : G ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [NoetherianSpace G] [ConnectedSpace G] [GrpObj (Over.mk f)] : IrreducibleSpace G := by
  letI := LocallyOfFiniteType.jacobsonSpace f
  apply irreducibleSpace_of_closedPoint_homogeneity
  intro x hx y hy
  let x' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨x, hx⟩).2
  let y' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨y, hy⟩).2
  let α := (GrpObj.mulRight (A := Over.mk f) x').symm ≪≫ (GrpObj.mulRight (A := Over.mk f) y')
  have hα : x' ≫ α.hom = y' := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, α]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  let β := (Over.forget (Spec (.of K))).mapIso α
  refine ⟨β.hom.homeomorph, ?_⟩
  change α.hom.left x = y
  have h := congr(($hα).left (IsLocalRing.closedPoint K))
  change α.hom.left (pointOfClosedPoint f x hx (IsLocalRing.closedPoint K)) =
    pointOfClosedPoint f y hy (IsLocalRing.closedPoint K) at h
  exact (congrArg (fun z : G ↦ α.hom.left z)
    (pointOfClosedPoint_apply f x hx (IsLocalRing.closedPoint K)).symm).trans
      (h.trans (pointOfClosedPoint_apply f y hy (IsLocalRing.closedPoint K)))

section Domain

variable {K B : Type u} [Field K] [IsAlgClosed K] [CommRing B] [HopfAlgebra K B]
  [Algebra.FiniteType K B] [IsReduced B]

include K in
/-- A reduced finite-type connected coordinate Hopf algebra over an algebraically
closed field is a domain. Connectedness is the original idempotent condition. -/
theorem isDomain_of_connected_reduced_finiteType_hopf
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    IsDomain B := by
  letI : Nontrivial B := (Bialgebra.counitAlgHom K B).domain_nontrivial
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have hp : PreconnectedSpace (PrimeSpectrum B) := by
    apply preconnectedSpace_iff_clopen.mpr
    intro V hV
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hV
    rcases hconn e he with rfl | rfl <;> simp
  letI := hp
  letI : ConnectedSpace (PrimeSpectrum B) := ⟨inferInstance⟩
  let H := CommHopfAlgCat.of K B
  let G := (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).obj (Opposite.op H)
  have hleft : G.X.left = Spec (.of B) := TauCeti.hopfSpec_obj_X_left K H
  letI : ConnectedSpace G.X.left := by
    rw [hleft]
    exact inferInstanceAs (ConnectedSpace (PrimeSpectrum B))
  letI : NoetherianSpace G.X.left := by rw [hleft]; infer_instance
  letI : IsReduced G.X.left := by rw [hleft]; infer_instance
  letI : GrpObj (Over.mk G.X.hom) := G.grp
  letI : LocallyOfFiniteType G.X.hom :=
    (TauCeti.algebraFiniteType_iff_locallyOfFiniteType_hopfSpec K H).mp inferInstance
  letI : IrreducibleSpace G.X.left := irreducibleSpace_of_connected_groupScheme G.X.hom
  apply (affine_isIntegral_iff (.of B)).mp
  rw [← hleft]
  exact isIntegral_of_irreducibleSpace_of_isReduced _

include K in
/-- Krull separation of the original augmentation ideal for connected
finite-type coordinate Hopf algebras follows from the proved domain theorem. -/
theorem augmentation_iInf_pow_eq_bot_of_connected_reduced_finiteType
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    (⨅ n : ℕ, (hopfAugmentationIdeal K B) ^ n) = ⊥ := by
  letI : IsDomain B := isDomain_of_connected_reduced_finiteType_hopf (K := K) hconn
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  apply Ideal.iInf_pow_eq_bot_of_isDomain
  intro h
  have hx : (1 : B) ∈ hopfAugmentationIdeal K B := by rw [h]; exact Submodule.mem_top
  have hz : (1 : K) = 0 := by
    simpa only [hopfAugmentationIdeal, RingHom.mem_ker, map_one] using hx
  exact one_ne_zero hz

end Domain
end ClassicalFPP
