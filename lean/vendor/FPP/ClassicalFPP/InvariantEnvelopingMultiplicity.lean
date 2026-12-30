import ClassicalFPP.FiniteSubspaceDensity
import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.RationalInvariantHom
import ClassicalFPP.EnvelopingActionCoaction
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.HarishChandraSubquotients
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (X : Representations.{u} P)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

theorem envelopingScalarTower (Y : Representations.{u} P) :
    letI := Y.envelopingModule
    IsScalarTower ℂ U Y.V := by
  letI := Y.envelopingModule
  constructor
  intro c a v
  change (ρ Y.action) (c • a) v = c • (ρ Y.action) a v
  rw [map_smul]
  rfl

/-- Enveloping-algebra equivariance implies pair equivariance for a
connected compact group. -/
theorem intertwines_restrictScalars_of_enveloping
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hA : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    {Y : Representations.{u} P}
    (f : letI := X.envelopingModule; letI := Y.envelopingModule; X.V →ₗ[U] Y.V) :
    letI := X.envelopingModule; letI := Y.envelopingModule
    letI := X.envelopingScalarTower; letI := Y.envelopingScalarTower
    X.Intertwines Y (f.restrictScalars ℂ) := by
  letI := X.envelopingModule
  letI := Y.envelopingModule
  letI := X.envelopingScalarTower
  letI := Y.envelopingScalarTower
  let a := f.restrictScalars ℂ
  have ha (x : g) (v : X.V) : a (X.action x v) = Y.action x (a v) := by
    have h := f.map_smul (UniversalEnvelopingAlgebra.ι ℂ x) v
    change a ((ρ X.action) (UniversalEnvelopingAlgebra.ι ℂ x) v) =
      (ρ Y.action) (UniversalEnvelopingAlgebra.ι ℂ x) (a v) at h
    rwa [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at h
  letI := X.coaction
  letI := Y.coaction
  exact ⟨ha, (colinear_of_lieIntertwining_of_connected hA hconn a (fun t v ↦ by
    rw [lieAction_apply, lieAction_apply, ← LinearMap.congr_fun (X.differential t),
      ← LinearMap.congr_fun (Y.differential t)]
    exact ha (P.inclusion t) v)).symm⟩

/-- For a connected compact group, pair irreducibility implies simplicity
for the enveloping algebra. -/
theorem enveloping_isSimpleModule_of_connected
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hA : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hX : X.IsIrreducible) : letI := X.envelopingModule; IsSimpleModule U X.V := by
  letI := X.envelopingModule
  letI := X.envelopingScalarTower
  letI := LieRingModule.compLieHom X.V X.action
  letI := LieModule.compLieHom X.V X.action
  have hι (x : g) (v : X.V) : UniversalEnvelopingAlgebra.ι ℂ x • v = ⁅x, v⁆ := by
    change (ρ X.action) (UniversalEnvelopingAlgebra.ι ℂ x) v = X.action x v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  exact (TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule hι).mp
    (X.lieIrreducible_of_connected hA hconn hX)

variable {T : Type v} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  (c : TauCeti.Comodule ℂ A T)

local notation "Hom" => TauCeti.Comodule.Hom ℂ A

/-- An occurring compact type of finite multiplicity suffices for
Schur's lemma on the underlying enveloping-algebra representation. -/
theorem envelopingEnd_scalar_of_finite_multiplicity
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hA : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hX : X.IsIrreducible)
    (hfin : letI := c; letI := X.coaction; Module.Finite ℂ (Hom T X.V))
    (hocc : letI := c; letI := X.coaction; ∃ f : Hom T X.V, f.toLinearMap ≠ 0) :
    letI := X.envelopingModule
    ∀ a : Module.End U X.V, ∃ z : ℂ, ∀ x, a x = z • x := by
  letI := c
  letI := X.coaction
  letI := X.envelopingModule
  letI := X.envelopingScalarTower
  letI := X.enveloping_isSimpleModule_of_connected hA hconn hX
  intro a
  let b := toComoduleHom (X.intertwines_restrictScalars_of_enveloping hA hconn a)
  let M := Hom T X.V
  letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  letI : FiniteDimensional ℂ M := hfin
  obtain ⟨f₀, hf₀⟩ := hocc
  letI : Nontrivial M := ⟨⟨f₀, 0, fun h ↦ hf₀ (congrArg TauCeti.Comodule.Hom.toLinearMap h)⟩⟩
  let action : Module.End ℂ M := postcompose b
  obtain ⟨z, hz⟩ := action.exists_eigenvalue
  obtain ⟨f, hf⟩ := hz.exists_hasEigenvector
  obtain ⟨t, ht⟩ : ∃ t : T, f t ≠ 0 := by
    by_contra! h
    exact hf.2 (TauCeti.Comodule.Hom.ext fun t ↦ h t)
  have htf : a (f t) = z • f t := DFunLike.congr_fun hf.apply_eq_smul t
  let J : Module.End U X.V := a - z • LinearMap.id
  have hJ : J (f t) = 0 := sub_eq_zero.mpr htf
  have hzero : J = 0 := by
    by_contra hn
    exact ht ((LinearMap.injective_of_ne_zero hn) (hJ.trans J.map_zero.symm))
  exact ⟨z, fun v ↦ sub_eq_zero.mp (LinearMap.congr_fun hzero v)⟩

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
local notation "cU" => EnvelopingCoaction.comodule P.adjoint hP

/-- Covariance of the enveloping action at algebraic compact points. -/
theorem atPoint_envelopingAction (p : A →ₐ[ℂ] ℂ) (a : U) (v : X.V) :
    atPoint p X.coaction (ρ X.action a v) =
      ρ X.action (atPoint p cU a) (atPoint p X.coaction v) := by
  let d := P.adjoint
  letI := d
  letI := X.coaction
  letI := TauCeti.Comodule.tensor ℂ A g X.V
  obtain ⟨m, hm⟩ := X.covariance
  have h (x : g) (v : X.V) :
      X.coact (X.action x v) = (TensorProduct.lift X.action.toLinearMap).rTensor A
        (TauCeti.Comodule.tensorCombine (d.coact x ⊗ₜ[ℂ] X.coact v)) := by
    have he := LinearMap.congr_fun m.map_coact (x ⊗ₜ[ℂ] v)
    change m.toLinearMap.rTensor A
      ((TauCeti.Comodule.tensor ℂ A g X.V).coact (x ⊗ₜ[ℂ] v)) =
      X.coact (m.toLinearMap (x ⊗ₜ[ℂ] v)) at he
    rw [hm] at he
    exact he.symm
  letI := cU
  letI := TauCeti.Comodule.tensor ℂ A U X.V
  let M : Hom (U ⊗[ℂ] X.V) X.V :=
    ⟨TensorProduct.lift (ρ X.action).toLinearMap,
      EnvelopingCoaction.action_rational d hP X.coaction X.action h⟩
  have he := atPoint_natural p M.toLinearMap M.map_coact (a ⊗ₜ[ℂ] v)
  rw [atPoint_tensor p cU X.coaction] at he
  exact he

/-- Evaluation on a compact intertwiner is rational for the adjoint
action on the enveloping algebra and the conjugation action on Hom. -/
def envelopingOnCompactHom (hA : AlgebraicPointsSeparate A)
    (f : letI := c; letI := X.coaction; Hom T X.V) :
    letI := cU
    letI := homComodule c X.coaction hA
    Hom U (T →ₗ[ℂ] X.V) := by
  letI := cU
  letI := c
  letI := X.coaction
  letI := homComodule c X.coaction hA
  let F : U →ₗ[ℂ] T →ₗ[ℂ] X.V :=
    { toFun := fun a ↦ (ρ X.action a).comp f.toLinearMap
      map_add' := by intro a b; ext t; simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
      map_smul' := by
        intro z a
        apply LinearMap.ext
        intro t
        change (ρ X.action (z • a)) (f t) = z • (ρ X.action a) (f t)
        rw [map_smul]
        rfl }
  refine ⟨F, colinear_of_algebraicPoints hA F (fun p a ↦ ?_)⟩
  ext t
  symm
  let q : WithConv (A →ₐ[ℂ] ℂ) := toConv p
  change atPoint p (homComodule c X.coaction hA) (F a) t = F (atPoint p cU a) t
  rw [show p = q.ofConv from rfl, homComodule_atPoint]
  change atPoint q.ofConv X.coaction (ρ X.action a (f (atPoint (q⁻¹).ofConv c t))) =
    ρ X.action (atPoint q.ofConv cU a) (f t)
  have hf := atPoint_natural q.ofConv f.toLinearMap f.map_coact (atPoint (q⁻¹).ofConv c t)
  change atPoint q.ofConv X.coaction (f (atPoint (q⁻¹).ofConv c t)) =
    f (atPoint q.ofConv c (atPoint (q⁻¹).ofConv c t)) at hf
  have ht : atPoint q.ofConv c (atPoint (q⁻¹).ofConv c t) = t := by
    rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  exact (X.atPoint_envelopingAction hP q.ofConv a (f (atPoint (q⁻¹).ofConv c t))).trans
    (congrArg (ρ X.action (atPoint q.ofConv cU a)) (hf.trans (congrArg f ht)))

/-- Averaging an enveloping operator that induces a compact intertwiner
retains its entire action on that copy of the compact type. -/
theorem average_envelopingOnCompactHom (E : FiniteCoalgebraDecomposition A)
    (hA : AlgebraicPointsSeparate A)
    (f k : letI := c; letI := X.coaction; Hom T X.V) (a : U)
    (ha : ∀ t, ρ X.action a (f t) = k t) :
    letI := E.decidable
    letI := cU
    let b := CompactHecke.averageAtTrivial E.summand E.internal E.trivial a
    (cU).coact b = b ⊗ₜ[ℂ] (1 : A) ∧ ∀ t, ρ X.action b (f t) = k t := by
  letI := E.decidable
  letI := cU
  letI := c
  letI := X.coaction
  letI := homComodule c X.coaction hA
  let F := X.envelopingOnCompactHom c hP hA f
  have hF : F a = k.toLinearMap := by
    apply LinearMap.ext
    intro t
    change ρ X.action a (f t) = k t
    exact ha t
  have hk : (homComodule c X.coaction hA).coact k.toLinearMap =
      k.toLinearMap ⊗ₜ[ℂ] (1 : A) := (homComodule_invariant_iff c X.coaction hA _).mpr k.map_coact
  refine ⟨CompactHecke.coact_averageAtTrivial E.summand E.internal E.trivial E.trivial_eq a, fun t ↦ ?_⟩
  have he := CompactHecke.map_averageAtTrivial E.summand E.internal E.trivial F a
  change F (CompactHecke.averageAtTrivial E.summand E.internal E.trivial a) =
    CompactHecke.averageAtTrivial E.summand E.internal E.trivial (F a) at he
  rw [hF, CompactHecke.averageAtTrivial_of_invariant E.summand E.internal E.trivial
    E.trivial_eq _ hk] at he
  have ht := LinearMap.congr_fun he t
  change ρ X.action (CompactHecke.averageAtTrivial E.summand E.internal E.trivial a) (f t) = k t at ht
  exact ht

/-- The invariant enveloping algebra acts transitively on the nonzero
vectors of an occurring compact multiplicity space. -/
theorem exists_fixed_enveloping_of_prescribed_multiplicity
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (E : FiniteCoalgebraDecomposition A) (hA : AlgebraicPointsSeparate A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hX : X.IsIrreducible)
    (hfin : letI := c; letI := X.coaction; Module.Finite ℂ (Hom T X.V))
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
    (f k : letI := c; letI := X.coaction; Hom T X.V)
    (hf : letI := c; letI := X.coaction; f.toLinearMap ≠ 0) :
    ∃ a : U, (cU).coact a = a ⊗ₜ[ℂ] (1 : A) ∧
      ∀ t, ρ X.action a (f t) = k t := by
  letI := c
  letI := X.coaction
  letI := X.envelopingModule
  letI := X.envelopingScalarTower
  letI := X.enveloping_isSimpleModule_of_connected hA hconn hX
  have hEnd := X.envelopingEnd_scalar_of_finite_multiplicity c hA hconn hX hfin ⟨f, hf⟩
  obtain ⟨a, ha⟩ := exists_smul_on_finite_subspace hEnd f.toLinearMap k.toLinearMap
    (simple_hom_injective c X.coaction hs f hf)
  letI := E.decidable
  letI := cU
  refine ⟨CompactHecke.averageAtTrivial E.summand E.internal E.trivial a, ?_⟩
  exact X.average_envelopingOnCompactHom c hP E hA f k a ha

/-- An invariant enveloping operator distinguishes nonisomorphic
irreducible joint modules on their prescribed copies of one compact type. -/
theorem exists_fixed_enveloping_distinguishing_pair_modules
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    {Y : Representations.{u} P} (E : FiniteCoalgebraDecomposition A)
    (hA : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (hXY : ¬ Nonempty (X ≅ Y))
    (f : letI := c; letI := X.coaction; Hom T X.V)
    (k : letI := c; letI := Y.coaction; Hom T Y.V) :
    ∃ a : U, (cU).coact a = a ⊗ₜ[ℂ] (1 : A) ∧
      (∀ t, ρ X.action a (f t) = f t) ∧ ∀ t, ρ Y.action a (k t) = 0 := by
  classical
  letI := c
  letI := X.coaction
  letI := Y.coaction
  letI := X.envelopingModule
  letI := Y.envelopingModule
  letI := X.envelopingScalarTower
  letI := Y.envelopingScalarTower
  letI := X.enveloping_isSimpleModule_of_connected hA hconn hX
  letI := Y.enveloping_isSimpleModule_of_connected hA hconn hY
  have h : ¬ Nonempty (X.V ≃ₗ[U] Y.V) := by
    rintro ⟨e⟩
    apply hXY
    let d := e.restrictScalars ℂ
    exact ⟨isoOfLinearEquiv d (X.intertwines_restrictScalars_of_enveloping hA hconn e.toLinearMap)⟩
  let b := Module.finBasis ℂ T
  obtain ⟨a, hx, hy⟩ := exists_smul_id_and_zero_on_finite_sets h
    (Finset.univ.image (fun i ↦ f (b i))) (Finset.univ.image (fun i ↦ k (b i)))
  have hfx : (ρ X.action a).comp f.toLinearMap = f.toLinearMap := by
    apply b.ext
    intro i
    exact hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hky : (ρ Y.action a).comp k.toLinearMap = 0 := by
    apply b.ext
    intro i
    exact hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  letI := E.decidable
  letI := cU
  have h₁ := X.average_envelopingOnCompactHom c hP E hA f f a (LinearMap.congr_fun hfx)
  have h₂ := Y.average_envelopingOnCompactHom c hP E hA k (0 : Hom T Y.V) a
    (LinearMap.congr_fun hky)
  exact ⟨CompactHecke.averageAtTrivial E.summand E.internal E.trivial a,
    h₁.1, h₁.2, h₂.2⟩

/-- A common matrix coefficient on the invariant enveloping algebra
identifies the two irreducible joint modules. -/
theorem iso_of_common_fixedEnveloping_coefficient
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    {Y : Representations.{u} P} (E : FiniteCoalgebraDecomposition A)
    (hA : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (f : letI := c; letI := X.coaction; Hom T X.V)
    (k : letI := c; letI := Y.coaction; Hom T Y.V)
    (p : Module.Dual ℂ X.V) (q : Module.Dual ℂ Y.V) (t : T) (hp : p (f t) ≠ 0)
    (he : ∀ a : U, (cU).coact a = a ⊗ₜ[ℂ] (1 : A) →
      p (ρ X.action a (f t)) = q (ρ Y.action a (k t))) :
    Nonempty (X ≅ Y) := by
  by_contra h
  obtain ⟨a, ha, hf, hk⟩ :=
    X.exists_fixed_enveloping_distinguishing_pair_modules c hP E hA hconn hX hY h f k
  exact hp (by simpa only [hf t, hk t, map_zero] using he a ha)

/-- If the invariant enveloping operators commute on a compact
multiplicity space, that occurring type has multiplicity one. -/
theorem finrank_compactHom_eq_one_of_commuting_fixed_enveloping
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (E : FiniteCoalgebraDecomposition A) (hA : AlgebraicPointsSeparate A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hX : X.IsIrreducible)
    (hfin : letI := c; letI := X.coaction; Module.Finite ℂ (Hom T X.V))
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
    (f : letI := c; letI := X.coaction; Hom T X.V)
    (hf : letI := c; letI := X.coaction; f.toLinearMap ≠ 0)
    (hcomm : ∀ a b : U, (cU).coact a = a ⊗ₜ[ℂ] (1 : A) →
      (cU).coact b = b ⊗ₜ[ℂ] (1 : A) → ∀ t, ρ X.action a (ρ X.action b (f t)) =
        ρ X.action b (ρ X.action a (f t))) :
    letI := c
    letI := X.coaction
    Module.finrank ℂ (Hom T X.V) = 1 := by
  letI := c
  letI := X.coaction
  let M := Hom T X.V
  letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  letI : FiniteDimensional ℂ M := hfin
  have hf₀ : (f : M) ≠ 0 := fun h ↦ hf (congrArg TauCeti.Comodule.Hom.toLinearMap h)
  letI : Nontrivial M := ⟨⟨f, 0, hf₀⟩⟩
  apply (finrank_eq_one_iff_of_nonzero' f hf₀).mpr
  intro k
  obtain ⟨a, ha, hk⟩ := X.exists_fixed_enveloping_of_prescribed_multiplicity c hP
    E hA hconn hX hfin hs f k hf
  letI := cU
  letI := homComodule c X.coaction hA
  let act : Module.End ℂ M :=
    { toFun := fun e ↦ by
        let F := X.envelopingOnCompactHom c hP hA e
        refine ⟨F a, (homComodule_invariant_iff c X.coaction hA _).mp ?_⟩
        have hz := F.map_coact_apply a
        rw [ha, TensorProduct.map_tmul, LinearMap.id_apply] at hz
        exact hz.symm
      map_add' := by
        intro e₁ e₂
        apply TauCeti.Comodule.Hom.ext
        intro t
        change ρ X.action a (e₁ t + e₂ t) = ρ X.action a (e₁ t) + ρ X.action a (e₂ t)
        exact (ρ X.action a).map_add _ _
      map_smul' := by
        intro z e
        apply TauCeti.Comodule.Hom.ext
        intro t
        change ρ X.action a (z • e t) = z • ρ X.action a (e t)
        exact (ρ X.action a).map_smul _ _ }
  obtain ⟨z, hz⟩ := act.exists_eigenvalue
  obtain ⟨e, he⟩ := hz.exists_hasEigenvector
  have he₀ : e.toLinearMap ≠ 0 := fun h ↦ he.2
    (TauCeti.Comodule.Hom.ext fun t ↦ LinearMap.congr_fun h t)
  obtain ⟨b, hb, hbf⟩ := X.exists_fixed_enveloping_of_prescribed_multiplicity c hP
    E hA hconn hX hfin hs e f he₀
  -- The same commutativity is used on the eigenvector by first
  -- expressing it as an invariant enveloping translate of the generator.
  obtain ⟨d, hd, hde⟩ := X.exists_fixed_enveloping_of_prescribed_multiplicity c hP
    E hA hconn hX hfin hs f e hf
  refine ⟨z, TauCeti.Comodule.Hom.ext fun t ↦ ?_⟩
  have hact := DFunLike.congr_fun he.apply_eq_smul t
  change ρ X.action a (e t) = z • e t at hact
  have hbd : (cU).coact (b * d) = (b * d) ⊗ₜ[ℂ] (1 : A) := by
    change EnvelopingCoaction.algebraMap P.adjoint hP (b * d) = _
    rw [map_mul]
    change (cU).coact b * (cU).coact d = _
    rw [hb, hd, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  change z • f t = k t
  calc
    _ = ρ X.action b (z • e t) := by rw [map_smul, hbf]
    _ = ρ X.action b (ρ X.action a (ρ X.action d (f t))) := by rw [hde, hact]
    _ = ρ X.action (b * d) (ρ X.action a (f t)) := by
      rw [hcomm a d ha hd t, map_mul, Module.End.mul_apply]
    _ = ρ X.action a (ρ X.action (b * d) (f t)) := (hcomm a (b * d) ha hbd t).symm
    _ = k t := by rw [map_mul, Module.End.mul_apply, hde, hbf, hk]

end ClassicalFPP.Representations
