import ClassicalFPP.PairComplex
import ClassicalFPP.RationalCoinduction

noncomputable section

open CategoryTheory

namespace ClassicalFPP.Representations

section Maps

universe u

variable {A B g : Type*} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {r : A →ₗ[ℂ] B} {M M' : Representations.{u} Q} {N N' T : Representations.{u} P}
  {e : N.V →ₗ[ℂ] M.V} {e' : N'.V →ₗ[ℂ] M'.V}

theorem IsZuckerman.hom_ext (h : IsZuckerman r M N e) {f k : T ⟶ N}
    (he : e.comp (linearMap f) = e.comp (linearMap k)) : f = k :=
  Representations.hom_ext (h.map_ext (morphism_intertwines f) (morphism_intertwines k) he)

/-- The morphism of Zuckerman objects determined by the two counits. -/
def IsZuckerman.map (h : IsZuckerman r M N e) (h' : IsZuckerman r M' N' e') (f : M ⟶ M') :
    N ⟶ N' :=
  let E := (h.existsUnique_map h' (linearMap f) (morphism_intertwines f)).exists
  ofMap E.choose E.choose_spec.1

@[simp] theorem IsZuckerman.counit_map (h : IsZuckerman r M N e) (h' : IsZuckerman r M' N' e')
    (f : M ⟶ M') :
    e'.comp (linearMap (h.map h' f)) = (linearMap f).comp e :=
  (h.existsUnique_map h' (linearMap f) (morphism_intertwines f)).exists.choose_spec.2

/-- Two realizations of the right adjoint at the same module are isomorphic over that module. -/
def IsZuckerman.iso {e₀ : N'.V →ₗ[ℂ] M.V} (h : IsZuckerman r M N e)
    (h' : IsZuckerman r M N' e₀) : N ≅ N' where
  hom := h.map h' (𝟙 M)
  inv := h'.map h (𝟙 M)
  hom_inv_id := h.hom_ext (by rw [linearMap_comp, ← LinearMap.comp_assoc, counit_map,
    linearMap_id, LinearMap.id_comp, counit_map, linearMap_id, LinearMap.id_comp, linearMap_id,
    LinearMap.comp_id])
  inv_hom_id := h'.hom_ext (by rw [linearMap_comp, ← LinearMap.comp_assoc, counit_map,
    linearMap_id, LinearMap.id_comp, counit_map, linearMap_id, LinearMap.id_comp, linearMap_id,
    LinearMap.comp_id])

@[simp] theorem IsZuckerman.counit_iso_hom {e₀ : N'.V →ₗ[ℂ] M.V} (h : IsZuckerman r M N e)
    (h' : IsZuckerman r M N' e₀) : e₀.comp (linearMap (h.iso h').hom) = e := by
  exact h.counit_map h' (𝟙 M)

theorem IsZuckerman.map_comp {M'' : Representations.{u} Q} {N'' : Representations.{u} P}
    {e'' : N''.V →ₗ[ℂ] M''.V} (h : IsZuckerman r M N e) (h' : IsZuckerman r M' N' e')
    (h'' : IsZuckerman r M'' N'' e'') (f : M ⟶ M') (g : M' ⟶ M'') :
    h.map h'' (f ≫ g) = h.map h' f ≫ h'.map h'' g := by
  apply h''.hom_ext
  simp only [linearMap_comp, ← LinearMap.comp_assoc, counit_map]
  rw [LinearMap.comp_assoc (linearMap (h.map h' f)) e', counit_map, ← LinearMap.comp_assoc]

theorem IsZuckerman.map_add (h : IsZuckerman r M N e) (h' : IsZuckerman r M' N' e')
    (f g : M ⟶ M') : h.map h' (f + g) = h.map h' f + h.map h' g := by
  apply h'.hom_ext
  simp only [counit_map, linearMap_add, LinearMap.comp_add, LinearMap.add_comp]

end Maps

section Functor

universe a v

variable {A : Type a} {B g : Type*} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (r : A →ₗ[ℂ] B)

/-- The additive Zuckerman functor constructed from the algebraic right adjoints. -/
def zuckermanFunctor : Representations.{max a v} Q ⥤ Representations.{max a v} P where
  obj M := M.zuckermanModule.{a, v} hP r
  map {M N} f := (Representations.isZuckerman_zuckermanModule.{a, v} M hP r).map (Representations.isZuckerman_zuckermanModule.{a, v} N hP r) f
  map_id M := (Representations.isZuckerman_zuckermanModule.{a, v} M hP r).hom_ext (by rw [IsZuckerman.counit_map]; rfl)
  map_comp {X Y Z} f g := IsZuckerman.map_comp
    (Representations.isZuckerman_zuckermanModule.{a, v} X hP r)
    (Representations.isZuckerman_zuckermanModule.{a, v} Y hP r)
    (Representations.isZuckerman_zuckermanModule.{a, v} Z hP r) f g

instance : (zuckermanFunctor.{a, v} (Q := Q) hP r).Additive where
  map_add {X Y f g} := IsZuckerman.map_add
    (Representations.isZuckerman_zuckermanModule.{a, v} X hP r)
    (Representations.isZuckerman_zuckermanModule.{a, v} Y hP r) f g

namespace Cochain

variable {I : Cochain.{max a v} Q} {J : Cochain.{max a v} P}
  (e : ∀ n, (J.term n).V →ₗ[ℂ] (I.term n).V)
  (h : ∀ n, IsZuckerman r (I.term n) (J.term n) (e n))
  (he : ∀ n, (e (n + 1)).comp (J.d n) = (I.d n).comp (e n))

include h he in
/-- Termwise choices of right-adjoint objects give the categorical functor
applied to the complex, up to isomorphism over its terms. -/
def isoMapZuckerman : J.toCategorical ≅
    ((zuckermanFunctor.{a, v} (Q := Q) hP r).mapHomologicalComplex (.up ℕ)).obj I.toCategorical := by
  let h₀ (n : ℕ) := Representations.isZuckerman_zuckermanModule.{a, v} (I.term n) hP r
  let E (n : ℕ) : J.term n ≅ (I.term n).zuckermanModule.{a, v} hP r := (h n).iso (h₀ n)
  refine HomologicalComplex.Hom.isoOfComponents E fun i j hij ↦ ?_
  change i + 1 = j at hij
  subst j
  change (E i).hom ≫ (h₀ i).map (h₀ (i + 1)) (I.toCategorical.d i (i + 1)) =
    J.toCategorical.d i (i + 1) ≫ (E (i + 1)).hom
  rw [I.toCategorical_d, J.toCategorical_d]
  apply (h₀ (i + 1)).hom_ext
  let f := ofMap (I.d i) (I.intertwines i)
  have hmap := (h₀ i).counit_map (h₀ (i + 1)) f
  have hsource : ((I.term i).zuckermanCounit.{a, v} hP r).comp (linearMap (E i).hom) = e i :=
    (h i).counit_iso_hom (h₀ i)
  have htarget : ((I.term (i + 1)).zuckermanCounit.{a, v} hP r).comp (linearMap (E (i + 1)).hom) =
      e (i + 1) := (h (i + 1)).counit_iso_hom (h₀ (i + 1))
  rw [linearMap_comp, ← LinearMap.comp_assoc, hmap, LinearMap.comp_assoc, hsource,
    linearMap_comp, ← LinearMap.comp_assoc, htarget]
  exact (he i).symm

end Cochain

include hP in
/-- The right-derived Zuckerman module is independent of the injective resolution
and the termwise right-adjoint realizations. -/
theorem equiv_of_isDerivedZuckerman_of_iso {M M' : Representations.{max a v} Q}
    {X Y : Representations.{max a v} P} {n : ℕ} (i : M ≅ M')
    (hX : IsDerivedZuckerman r n M X) (hY : IsDerivedZuckerman r n M' Y) :
    ∃ E : X.V ≃ₗ[ℂ] Y.V, X.Intertwines Y E.toLinearMap := by
  obtain ⟨I, J, e, h, he, hx⟩ := hX
  obtain ⟨I', J', e', h', he', hy⟩ := hY
  let F := zuckermanFunctor.{a, v} (Q := Q) hP r
  let I'₀ : CategoryTheory.InjectiveResolution M :=
    { cocomplex := I'.toCategorical.cocomplex
      injective := I'.toCategorical.injective
      ι := (CochainComplex.single₀ _).map i.hom ≫ I'.toCategorical.ι
      quasiIso := by infer_instance }
  let L := F.mapHomotopyEquiv (CategoryTheory.InjectiveResolution.homotopyEquiv I.toCategorical I'₀)
  obtain ⟨EX⟩ := J.nonempty_iso_of_isCohomology hx
  obtain ⟨EY⟩ := J'.nonempty_iso_of_isCohomology hy
  let H := HomologicalComplex.homologyFunctor (Representations.{max a v} P) (.up ℕ) n
  let E : X ≅ Y := EX ≪≫ H.mapIso (Cochain.isoMapZuckerman.{a, v} hP r e h he) ≪≫
    L.toHomologyIso n ≪≫ (H.mapIso (Cochain.isoMapZuckerman.{a, v} hP r e' h' he')).symm ≪≫ EY.symm
  exact ⟨(forgetLinear.mapIso E).toLinearEquiv, morphism_intertwines E.hom⟩

end Functor

end ClassicalFPP.Representations
