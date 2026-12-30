import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedPBW

noncomputable section

open Langlands.RealCoveringGroups Module
open TauCeti.UniversalEnvelopingAlgebra

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g k V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the complement of the smaller inducing subalgebra embeds in a complement
of the larger one, the canonical map on enveloping-algebra inductions is injective. -/
theorem exists_relativePBWInductionEmbedding
    (H : LieSubalgebra ℂ g) (J : LieSubalgebra ℂ k)
    (ιg : k →ₗ⁅ℂ⁆ g) (ιH : J →ₗ⁅ℂ⁆ H) (hι : ιg.comp J.incl = H.incl.comp ιH)
    (d : H →ₗ⁅ℂ⁆ Module.End ℂ V) (N : Submodule ℂ g) (M : Submodule ℂ k)
    (hN : IsCompl N H.toSubmodule) (hM : IsCompl M J.toSubmodule)
    (f : M →ₗ[ℂ] N) (hf : Function.Injective f)
    (hcompat : ∀ x : M, (f x : g) = ιg (x : k)) :
    let A := compactLieInducedModule H d
    let B := compactLieInducedModule J (d.comp ιH)
    ∃ F : B →ₗ[ℂ] A, Function.Injective F ∧
      (∀ (a : U k) (v : V), F (a • compactLieInducedGenerator J (d.comp ιH) v) =
        Umap ιg a • compactLieInducedGenerator H d v) ∧
      (∀ (a : U k) (x : B), F (a • x) = Umap ιg a • F x) := by
  classical
  intro A B
  let j := compactLieInducedGenerator H d
  let j' := compactLieInducedGenerator J (d.comp ιH)
  let _ : Module (U k) A := Module.compHom A (Umap ιg).toRingHom
  let _ : IsScalarTower ℂ (U k) A := IsScalarTower.of_algebraMap_smul (by
    intro c x
    change Umap ιg (algebraMap ℂ (U k) c) • x = c • x
    rw [AlgHom.commutes, algebraMap_smul])
  have hj (x : J) (v : V) : j ((d.comp ιH) x v) = ι (x : k) • j v := by
    have hx : ιg (x : k) = (ιH x : g) := DFunLike.congr_fun hι x
    change j (d (ιH x) v) = Umap ιg (ι (x : k)) • j v
    rw [map_ι, hx]
    exact (compactLieInducedGenerator_intertwines H d (ιH x) v).symm
  obtain ⟨F, hF, _⟩ := existsUnique_compactLieInduced_lift J (d.comp ιH) j hj
  have hF' (a : U k) (v : V) :
      F (a • j' v) = Umap ιg a • j v := by
    rw [map_smul, hF]
    rfl
  refine ⟨F.restrictScalars ℂ, ?_, hF', fun a x ↦ F.map_smul a x⟩
  obtain ⟨C, hC⟩ := (LinearMap.range f).exists_isCompl
  let I := Module.Free.ChooseBasisIndex ℂ M
  let K := Module.Free.ChooseBasisIndex ℂ C
  let b := Module.Free.chooseBasis ℂ M
  let c := Module.Free.chooseBasis ℂ C
  let bR := b.map (LinearEquiv.ofInjective f hf)
  let bN : Module.Basis (I ⊕ₗ K) ℂ N :=
    ((bR.prod c).map (Submodule.prodEquivOfIsCompl (LinearMap.range f) C hC)).reindex toLex
  have hNinl (i : I) : bN (Sum.inlₗ i) = f (b i) := by
    dsimp only [bN]
    rw [Basis.reindex_apply, Basis.map_apply, Submodule.coe_prodEquivOfIsCompl']
    change ((bR.prod c (Sum.inl i)).1 : N) + ((bR.prod c (Sum.inl i)).2 : N) = f (b i)
    rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero, add_zero]
    rfl
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder K := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder (Module.Free.ChooseBasisIndex ℂ H) := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder (Module.Free.ChooseBasisIndex ℂ J) := IsWellOrder.linearOrder WellOrderingRel
  let e : I ↪o (I ⊕ₗ K) :=
    { toFun := Sum.inlₗ
      inj' := toLex.injective.comp Sum.inl_injective
      map_rel_iff' := fun {_ _} ↦ Sum.Lex.inl_le_inl_iff }
  obtain ⟨E, hE, _⟩ := exists_compactLieInduced_PBW_equiv J (d.comp ιH) M hM b
    (Module.Free.chooseBasis ℂ J)
  obtain ⟨G, hG, _⟩ := exists_compactLieInduced_PBW_equiv H d N hN bN
    (Module.Free.chooseBasis ℂ H)
  let δ : (I →₀ ℕ) ↪ ((I ⊕ₗ K) →₀ ℕ) :=
    ⟨Finsupp.embDomain e.toEmbedding, Finsupp.embDomain_injective _⟩
  let L := F.restrictScalars ℂ
  let D := Finsupp.lmapDomain V ℂ δ
  have he : (G.toLinearMap.comp L).comp E.symm.toLinearMap = D := by
    apply Finsupp.lhom_ext
    intro α v
    let m := pbwMonomial ℂ k (fun i ↦ (b i : k)) (α.toMultiset.sort (· ≤ ·))
    have hm : E.symm (Finsupp.single α v) = m • j' v :=
      E.symm_apply_eq.mpr (hE α v).symm
    have hletters : (fun i ↦ (bN i : g)) ∘ e = fun i ↦ ιg (b i : k) := by
      funext i
      exact (congrArg Subtype.val (hNinl i)).trans (hcompat (b i))
    change G (F (E.symm (Finsupp.single α v))) = Finsupp.mapDomain δ (Finsupp.single α v)
    rw [hm, hF', map_pbwMonomial, Finsupp.mapDomain_single, ← hG (δ α) v]
    change G (pbwMonomial ℂ g (fun i ↦ ιg (b i : k)) (α.toMultiset.sort (· ≤ ·)) • j v) =
      G (pbwMonomial ℂ g (fun i ↦ (bN i : g))
        ((α.embDomain e.toEmbedding).toMultiset.sort (· ≤ ·)) • j v)
    rw [Finsupp.embDomain_eq_mapDomain]
    have hp := pbwMonomial_sort_toMultiset_mapDomain ℂ g e (fun i ↦ (bN i : g)) α
    rw [hletters] at hp
    exact congrArg (fun a : U g ↦ G (a • j v)) hp.symm
  have hcoord (x : B) : G (L x) = D (E x) := by
    have h := LinearMap.congr_fun he (E x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h
  intro x y hxy
  apply E.injective
  apply Finsupp.mapDomain_injective δ.injective
  exact (hcoord x).symm.trans ((congrArg G hxy).trans (hcoord y))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the two complements agree through the inclusion, restriction of
the larger enveloping induction is isomorphic to the smaller induction.
The isomorphism is the identity on the inducing vectors. -/
theorem exists_relativePBWInductionEquiv
    (H : LieSubalgebra ℂ g) (J : LieSubalgebra ℂ k)
    (ιg : k →ₗ⁅ℂ⁆ g) (ιH : J →ₗ⁅ℂ⁆ H) (hι : ιg.comp J.incl = H.incl.comp ιH)
    (d : H →ₗ⁅ℂ⁆ Module.End ℂ V) (N : Submodule ℂ g) (M : Submodule ℂ k)
    (hN : IsCompl N H.toSubmodule) (hM : IsCompl M J.toSubmodule)
    (f : M ≃ₗ[ℂ] N) (hcompat : ∀ x : M, (f x : g) = ιg (x : k)) :
    let A := compactLieInducedModule H d
    let B := compactLieInducedModule J (d.comp ιH)
    ∃ F : B ≃ₗ[ℂ] A,
      (∀ (a : U k) (v : V), F (a • compactLieInducedGenerator J (d.comp ιH) v) =
        Umap ιg a • compactLieInducedGenerator H d v) ∧
      (∀ (a : U k) (x : B), F (a • x) = Umap ιg a • F x) := by
  classical
  intro A B
  obtain ⟨F, hF, hgen, hact⟩ := exists_relativePBWInductionEmbedding H J ιg ιH hι d N M hN hM
    f.toLinearMap f.injective hcompat
  let I := Module.Free.ChooseBasisIndex ℂ M
  let b := Module.Free.chooseBasis ℂ M
  let c := b.map f
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder (Module.Free.ChooseBasisIndex ℂ H) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨E, hE, _⟩ := exists_compactLieInduced_PBW_equiv H d N hN c
    (Module.Free.chooseBasis ℂ H)
  let j := compactLieInducedGenerator J (d.comp ιH)
  have hsingle (a : I →₀ ℕ) (v : V) :
      E.symm (Finsupp.single a v) ∈ F.range := by
    let u := pbwMonomial ℂ k (fun i ↦ (b i : k)) (a.toMultiset.sort (· ≤ ·))
    refine ⟨u • j v, ?_⟩
    rw [hgen]
    apply E.injective
    rw [E.apply_symm_apply, ← hE a v, map_pbwMonomial]
    congr 3
    funext i
    exact (hcompat (b i)).symm
  have hsurj : Function.Surjective F := by
    intro x
    have htop : F.range.comap E.symm.toLinearMap = ⊤ := by
      apply top_unique
      intro w _
      exact Finsupp.induction_linear
        (motive := fun u ↦ u ∈ F.range.comap E.symm.toLinearMap) w
        (Submodule.zero_mem _) (fun _ _ ↦ Submodule.add_mem _) hsingle
    have hx : E x ∈ F.range.comap E.symm.toLinearMap := htop ▸ Submodule.mem_top
    change E.symm (E x) ∈ F.range at hx
    rw [E.symm_apply_apply] at hx
    exact LinearMap.mem_range.mp hx
  exact ⟨LinearEquiv.ofBijective F ⟨hF, hsurj⟩, hgen, hact⟩

/-- If the two subalgebras span the ambient Lie algebra, a complement of
their intersection in the second subalgebra is also a complement of the
first subalgebra in the ambient Lie algebra. -/
theorem exists_relativePBWComplements (H K : LieSubalgebra ℂ g)
    (hspan : H.toSubmodule ⊔ K.toSubmodule = ⊤) :
    ∃ (N : Submodule ℂ g) (M : Submodule ℂ K),
      IsCompl N H.toSubmodule ∧ IsCompl M (H.comap K.incl).toSubmodule ∧
      ∃ f : M ≃ₗ[ℂ] N, ∀ x : M, (f x : g) = ((x : K) : g) := by
  let J := (H.comap K.incl).toSubmodule
  obtain ⟨M, hM⟩ := J.exists_isCompl
  let N := M.map K.incl.toLinearMap
  refine ⟨N, M, ⟨?_, ?_⟩, hM.symm, ?_⟩
  · apply Submodule.disjoint_def.mpr
    rintro x ⟨y, hy, rfl⟩ hx
    have hyJ : y ∈ J := hx
    have hy0 := Submodule.disjoint_def.mp hM.disjoint y hyJ hy
    rw [hy0, map_zero]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx : x ∈ H.toSubmodule ⊔ K.toSubmodule := hspan ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    let y : K := ⟨v, hv⟩
    have hy : y ∈ J ⊔ M := hM.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy
    have haH : K.incl a ∈ H.toSubmodule := ha
    have he := congrArg K.incl hab
    rw [map_add] at he
    refine Submodule.mem_sup.mpr
      ⟨K.incl b, ⟨b, hb, rfl⟩, u + K.incl a, H.toSubmodule.add_mem hu haH, ?_⟩
    change K.incl b + (u + K.incl a) = u + K.incl y
    rw [← he]
    abel
  · let f : M →ₗ[ℂ] g := K.incl.toLinearMap.comp M.subtype
    have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
    have hr : LinearMap.range f = N := by rw [LinearMap.range_comp, Submodule.range_subtype]
    exact ⟨(LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr), fun _ ↦ rfl⟩

end ClassicalFPP
