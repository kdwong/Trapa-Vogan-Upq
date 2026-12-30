import SharedGK.RationalRepresentations.Points
import ClassicalFPP.TangentSubgroupProductDominance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeSpecializationProduct
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.FiniteStability
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Topology.Sober

noncomputable section

open AlgebraicGeometry CategoryTheory WithConv Set TopologicalSpace
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

universe u

variable {A B C : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]

private theorem convolution_comp_tensorProduct
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C) (p : (B ⊗[ℂ] C) →ₐ[ℂ] R) :
    toConv ((p.comp Algebra.TensorProduct.includeLeft).comp r.toAlgHom) *
      toConv ((p.comp Algebra.TensorProduct.includeRight).comp s.toAlgHom) =
      toConv (p.comp (subgroupProductCoordinate r s)) := by
  apply WithConv.ext
  ext a
  rw [AlgHom.convMul_apply]
  change Algebra.TensorProduct.lift
      ((p.comp Algebra.TensorProduct.includeLeft).comp r.toAlgHom)
      ((p.comp Algebra.TensorProduct.includeRight).comp s.toAlgHom) (fun _ _ ↦ Commute.all _ _)
      (Coalgebra.comul (R := ℂ) a) =
    p (Algebra.TensorProduct.map r.toAlgHom s.toAlgHom (Coalgebra.comul (R := ℂ) a))
  induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change p (r x ⊗ₜ[ℂ] (1 : C)) * p ((1 : B) ⊗ₜ[ℂ] s y) =
      p (r x ⊗ₜ[ℂ] s y)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem subgroupProductCoordinate_universallyInjective
    (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C)
    (hr : Function.Surjective r) (hs : Function.Surjective s)
    (h : ∀ (F : Type u) [Field F] [Algebra ℂ F]
      (p : B →ₐ[ℂ] F) (q : C →ₐ[ℂ] F),
      p.comp r.toAlgHom = q.comp s.toAlgHom →
      p.comp r.toAlgHom = (Algebra.ofId ℂ F).comp (Bialgebra.counitAlgHom ℂ A)) :
    UniversallyInjective (Spec.map (CommRingCat.ofHom (subgroupProductCoordinate r s).toRingHom)) := by
  let m := subgroupProductCoordinate r s
  apply ((tfae_universallyInjective (f := Spec.map (CommRingCat.ofHom m.toRingHom))).out 0 1).mpr
  intro F _ x y hxy
  obtain ⟨X, rfl⟩ := Spec.map_surjective x
  obtain ⟨Y, rfl⟩ := Spec.map_surjective y
  have hm : CommRingCat.ofHom m.toRingHom ≫ X =
      CommRingCat.ofHom m.toRingHom ≫ Y :=
    Spec.map_injective (by simpa only [Spec.map_comp] using hxy)
  letI : Algebra ℂ F := (X.hom.comp (algebraMap ℂ (B ⊗[ℂ] C))).toAlgebra
  let P : (B ⊗[ℂ] C) →ₐ[ℂ] F := { X.hom with commutes' := fun _ ↦ rfl }
  let Q : (B ⊗[ℂ] C) →ₐ[ℂ] F :=
    { Y.hom with
      commutes' := fun c ↦ by
        have h := congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of F ↦
          f.hom (algebraMap ℂ A c)) hm
        change X.hom (m (algebraMap ℂ A c)) = Y.hom (m (algebraMap ℂ A c)) at h
        rw [m.commutes] at h
        exact h.symm }
  have hPQ : P.comp m = Q.comp m := AlgHom.ext fun a ↦ congrArg
    (fun f : CommRingCat.of A ⟶ CommRingCat.of F ↦ f.hom a) hm
  let a := toConv (P.comp (Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] C))
  let b := toConv (P.comp (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] B ⊗[ℂ] C))
  let a' := toConv (Q.comp (Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] C))
  let b' := toConv (Q.comp (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] B ⊗[ℂ] C))
  let R := pointPullback r (F := F)
  let S := pointPullback s (F := F)
  have he : R a * S b = R a' * S b' :=
    (convolution_comp_tensorProduct r s P).trans
      ((congrArg toConv hPQ).trans (convolution_comp_tensorProduct r s Q).symm)
  have hab : R (a'⁻¹ * a) = S (b' * b⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv]
    calc
      _ = (R a')⁻¹ * (R a * S b) * (S b)⁻¹ := by group
      _ = _ := by rw [he]; group
  have h1 : R (a'⁻¹ * a) = 1 := by
    apply WithConv.ext
    exact h F (a'⁻¹ * a).ofConv (b' * b⁻¹).ofConv (congrArg ofConv hab)
  have hR : Function.Injective R := by
    intro x y hxy
    apply WithConv.ext
    apply AlgHom.ext
    intro z
    obtain ⟨w, rfl⟩ := hr z
    exact AlgHom.congr_fun (congrArg ofConv hxy) w
  have hS : Function.Injective S := by
    intro x y hxy
    apply WithConv.ext
    apply AlgHom.ext
    intro z
    obtain ⟨w, rfl⟩ := hs z
    exact AlgHom.congr_fun (congrArg ofConv hxy) w
  have ha : a = a' := (inv_mul_eq_one.mp (hR (h1.trans (map_one R).symm))).symm
  have hb : b = b' := hS (mul_left_cancel (show R a' * S b = R a' * S b' by
    simpa only [ha] using he))
  have hQ : P = Q := by
    apply Algebra.TensorProduct.ext
    · exact congrArg ofConv ha
    · exact congrArg ofConv hb
  exact congrArg (fun a : CommRingCat.of (B ⊗[ℂ] C) ⟶ .of F ↦ Spec.map a)
    (CommRingCat.hom_ext (congrArg AlgHom.toRingHom hQ))

private def extendPoint {H R : Type*} [CommRing H] [HopfAlgebra ℂ H]
    [CommRing R] [Algebra ℂ R] :
    WithConv (H →ₐ[ℂ] ℂ) →* WithConv (H →ₐ[ℂ] R) where
  toFun p := toConv ((Algebra.ofId ℂ R).comp p.ofConv)
  map_one' := by
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    exact (Algebra.ofId ℂ R).commutes (Bialgebra.counitAlgHom ℂ H x)
  map_mul' p q := congrArg toConv (AlgHom.comp_convMul_distrib (Algebra.ofId ℂ R) p q)

private def twoSidedTranslation {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (p q : WithConv (H →ₐ[ℂ] ℂ)) : H →ₐ[ℂ] H :=
  (extendPoint p * toConv (AlgHom.id ℂ H) * extendPoint q).ofConv

private theorem comp_twoSidedTranslation {H R : Type*} [CommRing H] [HopfAlgebra ℂ H]
    [CommRing R] [Algebra ℂ R] (f : H →ₐ[ℂ] R) (p q : WithConv (H →ₐ[ℂ] ℂ)) :
    toConv (f.comp (twoSidedTranslation p q)) =
      extendPoint p * toConv f * extendPoint q := by
  have hf : f.comp (Algebra.ofId ℂ H) = Algebra.ofId ℂ R := by
    apply AlgHom.ext
    intro z
    exact f.commutes z
  change toConv (f.comp
    (toConv ((Algebra.ofId ℂ H).comp p.ofConv) * toConv (AlgHom.id ℂ H) *
      toConv ((Algebra.ofId ℂ H).comp q.ofConv)).ofConv) =
    toConv ((Algebra.ofId ℂ R).comp p.ofConv) * toConv f *
      toConv ((Algebra.ofId ℂ R).comp q.ofConv)
  simp only [AlgHom.comp_convMul_distrib, ofConv_toConv, toConv_ofConv,
    ← AlgHom.comp_assoc, hf, AlgHom.comp_id]

private def twoSidedTranslationEquiv {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (p q : WithConv (H →ₐ[ℂ] ℂ)) : H ≃ₐ[ℂ] H := by
  refine AlgEquiv.ofAlgHom (twoSidedTranslation p q) (twoSidedTranslation p⁻¹ q⁻¹) ?_ ?_
  · apply WithConv.toConv_injective
    rw [comp_twoSidedTranslation]
    change extendPoint p⁻¹ *
      (extendPoint p * toConv (AlgHom.id ℂ H) * extendPoint q) * extendPoint q⁻¹ = _
    simp only [map_inv]
    group
  · apply WithConv.toConv_injective
    rw [comp_twoSidedTranslation]
    change extendPoint p *
      (extendPoint p⁻¹ * toConv (AlgHom.id ℂ H) * extendPoint q⁻¹) * extendPoint q = _
    simp only [map_inv]
    group

private theorem extendPoint_restriction {H J R : Type*}
    [CommRing H] [HopfAlgebra ℂ H] [CommRing J] [HopfAlgebra ℂ J]
    [CommRing R] [Algebra ℂ R] (r : H →ₐc[ℂ] J) (p : WithConv (J →ₐ[ℂ] ℂ)) :
    toConv ((extendPoint p : WithConv (J →ₐ[ℂ] R)).ofConv.comp r.toAlgHom) =
      extendPoint (toConv (p.ofConv.comp r.toAlgHom)) := by
  change toConv (((Algebra.ofId ℂ R).comp p.ofConv).comp r.toAlgHom) =
    toConv ((Algebra.ofId ℂ R).comp (p.ofConv.comp r.toAlgHom))
  rw [AlgHom.comp_assoc]

private theorem translation_subgroupProductCoordinate
    (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (q : WithConv (C →ₐ[ℂ] ℂ)) :
    let e := Algebra.TensorProduct.congr (twoSidedTranslationEquiv p 1)
      (twoSidedTranslationEquiv 1 q)
    let d := twoSidedTranslationEquiv
      (toConv (p.ofConv.comp r.toAlgHom)) (toConv (q.ofConv.comp s.toAlgHom))
    e.toAlgHom.comp (subgroupProductCoordinate r s) =
      (subgroupProductCoordinate r s).comp d.toAlgHom := by
  intro e d
  let I : B →ₐ[ℂ] B ⊗[ℂ] C := Algebra.TensorProduct.includeLeft
  let J : C →ₐ[ℂ] B ⊗[ℂ] C := Algebra.TensorProduct.includeRight
  have hi : e.toAlgHom.comp I = I.comp (twoSidedTranslation p 1) :=
    Algebra.TensorProduct.map_comp_includeLeft _ _
  have hj : e.toAlgHom.comp J = J.comp (twoSidedTranslation 1 q) :=
    Algebra.TensorProduct.map_comp_includeRight _ _
  have hl (H R : Type u) [CommRing H] [HopfAlgebra ℂ H] [CommRing R] [Algebra ℂ R]
      (f : H →ₐ[ℂ] R) (p : WithConv (H →ₐ[ℂ] ℂ)) :
      f.comp (twoSidedTranslation p 1) = (extendPoint p * toConv f).ofConv := by
    apply WithConv.toConv_injective
    rw [comp_twoSidedTranslation, map_one, mul_one, toConv_ofConv]
  have hr (H R : Type u) [CommRing H] [HopfAlgebra ℂ H] [CommRing R] [Algebra ℂ R]
      (f : H →ₐ[ℂ] R) (q : WithConv (H →ₐ[ℂ] ℂ)) :
      f.comp (twoSidedTranslation 1 q) = (toConv f * extendPoint q).ofConv := by
    apply WithConv.toConv_injective
    rw [comp_twoSidedTranslation, map_one, one_mul, toConv_ofConv]
  apply WithConv.toConv_injective
  rw [← convolution_comp_tensorProduct r s e.toAlgHom]
  change toConv ((e.toAlgHom.comp I).comp r.toAlgHom) *
    toConv ((e.toAlgHom.comp J).comp s.toAlgHom) = _
  rw [hi, hj, hl B (B ⊗[ℂ] C) I p, hr C (B ⊗[ℂ] C) J q, AlgHom.convMul_comp_bialgHom_distrib,
    AlgHom.convMul_comp_bialgHom_distrib, toConv_ofConv, toConv_ofConv,
    extendPoint_restriction, extendPoint_restriction]
  change _ = toConv ((subgroupProductCoordinate r s).comp
    (twoSidedTranslation _ _))
  rw [comp_twoSidedTranslation]
  have hm : toConv (subgroupProductCoordinate r s) =
      toConv (I.comp r.toAlgHom) * toConv (J.comp s.toAlgHom) := by
    simpa only [AlgHom.id_comp] using
      (convolution_comp_tensorProduct r s (AlgHom.id ℂ (B ⊗[ℂ] C))).symm
  rw [hm]
  simp only [mul_assoc]

private theorem closedPoint_algHom {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] (x : PrimeSpectrum R)
    (hx : x ∈ closedPoints (PrimeSpectrum R)) :
    ∃ p : R →ₐ[ℂ] ℂ, RingHom.ker p.toRingHom = x.asIdeal := by
  letI : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  letI : Field (R ⧸ x.asIdeal) := Ideal.Quotient.field _
  letI : Module.Finite ℂ (R ⧸ x.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing ℂ _
  let e : ℂ ≃ₐ[ℂ] R ⧸ x.asIdeal :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ x.asIdeal), ?_⟩
  ext a
  change e.symm (Ideal.Quotient.mk x.asIdeal a) = 0 ↔ a ∈ x.asIdeal
  rw [← map_zero e.symm, e.symm.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

local instance finiteType_tensorProduct [Algebra.FiniteType ℂ B] [Algebra.FiniteType ℂ C] :
    Algebra.FiniteType ℂ (B ⊗[ℂ] C) :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ B)
    (inferInstance : Algebra.FiniteType B (B ⊗[ℂ] C))

private theorem translation_transitive
    (x y : PrimeSpectrum (B ⊗[ℂ] C))
    [Algebra.FiniteType ℂ B] [Algebra.FiniteType ℂ C]
    (hx : x ∈ closedPoints _) (hy : y ∈ closedPoints _) :
    ∃ (p : WithConv (B →ₐ[ℂ] ℂ)) (q : WithConv (C →ₐ[ℂ] ℂ)),
      let e := Algebra.TensorProduct.congr (twoSidedTranslationEquiv p 1)
        (twoSidedTranslationEquiv 1 q)
      PrimeSpectrum.comap e.toRingEquiv.toRingHom x = y := by
  let T := B ⊗[ℂ] C
  let I : B →ₐ[ℂ] T := Algebra.TensorProduct.includeLeft
  let J : C →ₐ[ℂ] T := Algebra.TensorProduct.includeRight
  obtain ⟨P, hP⟩ := closedPoint_algHom x hx
  obtain ⟨Q, hQ⟩ := closedPoint_algHom y hy
  let p := toConv (Q.comp I) * (toConv (P.comp I))⁻¹
  let q := (toConv (P.comp J))⁻¹ * toConv (Q.comp J)
  let e := Algebra.TensorProduct.congr (twoSidedTranslationEquiv p 1)
    (twoSidedTranslationEquiv 1 q)
  refine ⟨p, q, ?_⟩
  have hi : e.toAlgHom.comp I = I.comp (twoSidedTranslation p 1) :=
    Algebra.TensorProduct.map_comp_includeLeft _ _
  have hj : e.toAlgHom.comp J = J.comp (twoSidedTranslation 1 q) :=
    Algebra.TensorProduct.map_comp_includeRight _ _
  have hpq : P.comp e.toAlgHom = Q := by
    apply Algebra.TensorProduct.ext
    · change (P.comp e.toAlgHom).comp I = Q.comp I
      rw [AlgHom.comp_assoc]
      change P.comp (e.toAlgHom.comp I) = Q.comp I
      rw [hi, ← AlgHom.comp_assoc]
      apply WithConv.toConv_injective
      change toConv ((P.comp I).comp (twoSidedTranslation p 1)) = _
      rw [comp_twoSidedTranslation, map_one, mul_one]
      change p * toConv (P.comp I) = _
      dsimp only [p]
      group
    · change (P.comp e.toAlgHom).comp J = Q.comp J
      rw [AlgHom.comp_assoc]
      change P.comp (e.toAlgHom.comp J) = Q.comp J
      rw [hj, ← AlgHom.comp_assoc]
      apply WithConv.toConv_injective
      change toConv ((P.comp J).comp (twoSidedTranslation 1 q)) = _
      rw [comp_twoSidedTranslation, map_one, one_mul]
      change toConv (P.comp J) * q = _
      dsimp only [q]
      group
  apply PrimeSpectrum.ext
  ext a
  change e a ∈ x.asIdeal ↔ a ∈ y.asIdeal
  rw [← hP, ← hQ]
  change P (e a) = 0 ↔ Q a = 0
  rw [show P (e a) = Q a from AlgHom.congr_fun hpq a]
-- This is the topological argument in Langlands.RealCoveringGroups, applied to prime spectra.
/-- If a continuous injective map has dense image in an irreducible space
and equivariant homeomorphisms act transitively on the closed points of its
Noetherian Jacobson source, then the source is irreducible.
-/
private theorem irreducibleSpace_of_denseRange_injective_of_closedPointTranslations
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NoetherianSpace X] [QuasiSober X] [JacobsonSpace X]
    [IrreducibleSpace Y] [QuasiSober Y] [T0Space Y]
    (f : X → Y) (hf : Continuous f) (hd : DenseRange f) (hi : Function.Injective f)
    (htrans : ∀ x ∈ closedPoints X, ∀ y ∈ closedPoints X,
      ∃ (a : X ≃ₜ X) (b : Y ≃ₜ Y), a x = y ∧ ∀ z, f (a z) = b (f z)) :
    IrreducibleSpace X := by
  classical
  let cs := NoetherianSpace.finite_irreducibleComponents (α := X).toFinset
  let ds := cs.image (fun C ↦ closure (f '' C))
  have hcs : (↑cs : Set (Set X)) = irreducibleComponents X := Set.Finite.coe_toFinset _
  have hclosed : ∀ D ∈ ds, IsClosed D := by
    intro D hD
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hD
    exact isClosed_closure
  have hcover : (univ : Set Y) ⊆ ⋃₀ (↑ds : Set (Set Y)) := by
    rw [← hd.closure_range, Set.sUnion_eq_biUnion]
    apply closure_minimal
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      have hC' : C ∈ cs := by change C ∈ (↑cs : Set (Set X)); rwa [hcs]
      exact mem_iUnion₂.mpr
        ⟨closure (f '' C), Finset.mem_image.mpr ⟨C, hC', rfl⟩, subset_closure ⟨x, hxC, rfl⟩⟩
    · exact ds.finite_toSet.isClosed_biUnion hclosed
  obtain ⟨D, hD, hall⟩ := (isIrreducible_iff_sUnion_isClosed.mp
    ((irreducibleSpace_def Y).mp inferInstance)) ds hclosed hcover
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
  have hC' : C ∈ irreducibleComponents X := by rw [← hcs]; exact hC
  have hCc := isClosed_of_mem_irreducibleComponents C hC'
  let ξ := hC'.1.genericPoint
  have hξ : IsGenericPoint ξ C := hC'.1.isGenericPoint_genericPoint hCc
  have hfξ : IsGenericPoint (f ξ) (univ : Set Y) := by
    rw [show (univ : Set Y) = closure (f '' C) from hall.antisymm (subset_univ _)]
    exact hξ.image hf
  obtain ⟨U, hU, hUne, hUC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC'
  obtain ⟨x, hxU, hxc⟩ := nonempty_inter_closedPoints hUne hU.isLocallyClosed
  have hclosedPts : closedPoints X ⊆ C := by
    intro y hyc
    obtain ⟨a, b, hxy, he⟩ := htrans x hxc y hyc
    have hb : IsGenericPoint (b (f ξ)) (univ : Set Y) := by
      have hb := hfξ.image b.continuous
      rwa [image_univ, b.surjective.range_eq, closure_univ] at hb
    have hfix : a ξ = ξ := hi ((he ξ).trans (hb.eq hfξ))
    have ha := hξ.image a.continuous
    rw [hfix] at ha
    have hCa : closure (a '' C) = C := ha.def.symm.trans hξ.def
    rw [← hCa, ← hxy]
    exact subset_closure ⟨x, hUC hxU, rfl⟩
  have hCuniv : C = univ := by
    apply (subset_univ C).antisymm
    rw [← closure_closedPoints]
    exact closure_minimal hclosedPts hCc
  apply (irreducibleSpace_def X).mpr
  change IsIrreducible (univ : Set X)
  rw [← hCuniv]
  exact hC'.1

/-- A dominant product of affine subgroups with trivial intersection
on field-valued points has connected factors. -/
theorem idempotent_trivial_of_dominant_subgroup_product
    [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B] [Algebra.FiniteType ℂ C] [IsDomain A]
    (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C)
    (hr : Function.Surjective r) (hs : Function.Surjective s)
    (hm : Function.Injective (subgroupProductCoordinate r s))
    (h : ∀ (F : Type u) [Field F] [Algebra ℂ F]
      (p : B →ₐ[ℂ] F) (q : C →ₐ[ℂ] F),
      p.comp r.toAlgHom = q.comp s.toAlgHom →
      p.comp r.toAlgHom = (Algebra.ofId ℂ F).comp (Bialgebra.counitAlgHom ℂ A)) :
    ∀ x : C, x * x = x → x = 0 ∨ x = 1 := by
  let T := B ⊗[ℂ] C
  let m := subgroupProductCoordinate r s
  let f : PrimeSpectrum T → PrimeSpectrum A := PrimeSpectrum.comap m.toRingHom
  letI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ _
  letI : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := ℂ)
  have hd : DenseRange f := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical m.toRingHom).mpr
    rw [(RingHom.injective_iff_ker_eq_bot m.toRingHom).mp hm]
    exact bot_le
  letI := subgroupProductCoordinate_universallyInjective r s hr hs h
  have hi : Function.Injective f :=
    Scheme.Hom.injective (Spec.map (CommRingCat.ofHom m.toRingHom))
  letI : IrreducibleSpace (PrimeSpectrum T) := by
    apply irreducibleSpace_of_denseRange_injective_of_closedPointTranslations
      f (PrimeSpectrum.continuous_comap _) hd hi
    intro x hx y hy
    obtain ⟨p, q, hpq⟩ := translation_transitive x y hx hy
    let e := Algebra.TensorProduct.congr (twoSidedTranslationEquiv p 1)
      (twoSidedTranslationEquiv 1 q)
    let d := twoSidedTranslationEquiv
      (toConv (p.ofConv.comp r.toAlgHom)) (toConv (q.ofConv.comp s.toAlgHom))
    refine ⟨(PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).symm,
      (PrimeSpectrum.homeomorphOfRingEquiv d.toRingEquiv).symm, hpq, fun z ↦ ?_⟩
    change PrimeSpectrum.comap m.toRingHom (PrimeSpectrum.comap e.toRingEquiv.toRingHom z) =
      PrimeSpectrum.comap d.toRingEquiv.toRingHom (PrimeSpectrum.comap m.toRingHom z)
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    exact congrArg (fun a : A →ₐ[ℂ] T ↦ PrimeSpectrum.comap a.toRingHom z)
      (translation_subgroupProductCoordinate r s p q)
  letI : IrreducibleSpace (Spec (CommRingCat.of T)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum T))
  letI : IsReduced T := isReduced_hopf_overComplex
  letI : IsDomain T := (affine_isIntegral_iff (.of T)).mp
    (isIntegral_of_irreducibleSpace_of_isReduced _)
  intro x hx
  letI : Nontrivial B := (Bialgebra.counitAlgHom ℂ B).domain_nontrivial
  let l : C →ₐ[ℂ] B ⊗[ℂ] C := Algebra.TensorProduct.includeRight
  have hl : Function.Injective l := Algebra.TensorProduct.includeRight_injective
    (algebraMap ℂ B).injective
  have he : l x * (l x - 1) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, hx, sub_self]
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl (hl (h.trans (map_zero l).symm))
  · exact Or.inr (hl ((sub_eq_zero.mp h).trans (map_one l).symm))

end ClassicalFPP.RationalComodule
