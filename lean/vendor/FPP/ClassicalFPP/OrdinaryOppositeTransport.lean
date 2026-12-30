import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.PairTensor
import ClassicalFPP.SeparatingPointRestriction

/-! Conjugation of ordinary algebraic induction by a central compact point. -/

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule

set_option quotPrecheck false
set_option maxHeartbeats 1000000
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

/-- Translation by a central point is colinear for every rational action. -/
theorem centralPoint_colinear {A V : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] (hA : AlgebraicPointsSeparate A)
    (k : WithConv (A →ₐ[ℂ] ℂ)) (hk : ∀ q, k * q = q * k) (c : TauCeti.Comodule ℂ A V) :
    (atPoint k.ofConv c).rTensor A ∘ₗ c.coact = c.coact ∘ₗ atPoint k.ofConv c := by
  apply colinear_of_algebraicPoints hA
  intro q v
  rw [← atPoint_convMul c k (WithConv.toConv q), ← atPoint_convMul c (WithConv.toConv q) k, hk]

/-- Commutation with the subgroup over its own coordinate algebra
gives colinearity after restriction, including for a quotient of that
coordinate algebra. -/
theorem restrictedPoint_colinear {A B V : Type*}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V]
    (r : A →ₐc[ℂ] B) (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk : Commute (WithConv.toConv ((Algebra.ofId ℂ B).comp k.ofConv))
      (WithConv.toConv r.toAlgHom))
    (c : TauCeti.Comodule ℂ A V) (v : V) :
    TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap
      (c.coact (atPoint k.ofConv c v)) =
    TensorProduct.map (atPoint k.ofConv c) r.toCoalgHom.toLinearMap (c.coact v) := by
  let kB := WithConv.toConv ((Algebra.ofId ℂ B).comp k.ofConv)
  let rB := WithConv.toConv r.toAlgHom
  let l := Algebra.TensorProduct.lift rB.ofConv kB.ofConv (fun _ _ ↦ Commute.all _ _)
  let m := Algebra.TensorProduct.lift kB.ofConv rB.ofConv (fun _ _ ↦ Commute.all _ _)
  have h (a : A) : l (Coalgebra.comul (R := ℂ) a) = m (Coalgebra.comul (R := ℂ) a) := by
    rw [← AlgHom.convMul_apply, ← AlgHom.convMul_apply, hk.eq]
  have h₀ (t : V ⊗[ℂ] A) :
      TensorProduct.map LinearMap.id l.toLinearMap ((Coalgebra.comul.lTensor V) t) =
      TensorProduct.map LinearMap.id m.toLinearMap ((Coalgebra.comul.lTensor V) t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul z a => simp [h a]
  have hl (t : V ⊗[ℂ] A) :
      TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap
        (c.coact (LinearMap.tensorComponent k.ofConv.toLinearMap t)) =
      TensorProduct.map LinearMap.id l.toLinearMap
        (TensorProduct.assoc ℂ V A A ((c.coact.rTensor A) t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul z a =>
      simp only [LinearMap.tensorComponent_tmul, LinearMap.rTensor_tmul, map_smul]
      induction c.coact z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, TensorProduct.add_tmul, smul_add, hp, hq]
      | tmul z b =>
        simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply]
        change (k.ofConv a • z) ⊗ₜ[ℂ] r b =
          z ⊗ₜ[ℂ] (r b * algebraMap ℂ B (k.ofConv a))
        rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
  have hm (t : V ⊗[ℂ] A) :
      TensorProduct.map (atPoint k.ofConv c) r.toCoalgHom.toLinearMap t =
      TensorProduct.map LinearMap.id m.toLinearMap
        (TensorProduct.assoc ℂ V A A ((c.coact.rTensor A) t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul z a =>
      change (LinearMap.tensorComponent k.ofConv.toLinearMap (c.coact z)) ⊗ₜ[ℂ] r a = _
      rw [LinearMap.rTensor_tmul]
      induction c.coact z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, TensorProduct.add_tmul, hp, hq]
      | tmul z b =>
        simp only [LinearMap.tensorComponent_tmul, TensorProduct.map_tmul, TensorProduct.assoc_tmul,
          LinearMap.id_apply, AlgHom.toLinearMap_apply]
        change (k.ofConv b • z) ⊗ₜ[ℂ] r a =
          z ⊗ₜ[ℂ] (algebraMap ℂ B (k.ofConv b) * r a)
        rw [TensorProduct.smul_tmul, Algebra.smul_def]
  rw [show atPoint k.ofConv c v = LinearMap.tensorComponent k.ofConv.toLinearMap (c.coact v) from rfl,
    hl, hm, TauCeti.Comodule.coassoc_apply]
  exact h₀ (c.coact v)

private theorem coordinatePoint_mul_tensorComponent {D : Type*} [CommRing D] [Bialgebra ℂ D]
    (u v : D →ₐ[ℂ] ℂ) (x : D) :
    (WithConv.toConv u * WithConv.toConv v).ofConv x =
      u (LinearMap.tensorComponent v.toLinearMap (Coalgebra.comul (R := ℂ) x)) := by
  rw [AlgHom.convMul_apply]
  induction Coalgebra.comul (R := ℂ) x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]

/-- On a coordinate algebra with separating points, the bialgebra
structure is determined by identity and multiplication of points. -/
def bialgEquivOfPointMultiplication {B C : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] (E : B ≃ₐ[ℂ] C) (hC : AlgebraicPointsSeparate C)
    (F : WithConv (C →ₐ[ℂ] ℂ) →* WithConv (B →ₐ[ℂ] ℂ))
    (hF : ∀ q, (F q).ofConv = q.ofConv.comp E.toAlgHom) : B ≃ₐc[ℂ] C := by
  let f := E.toAlgHom
  have h₁ : (Bialgebra.counitAlgHom ℂ C).comp f = Bialgebra.counitAlgHom ℂ B := by
    have h := congrArg WithConv.ofConv (map_one F)
    rw [hF] at h
    exact h
  have hΔ : (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom ℂ B) =
      (Bialgebra.comulAlgHom ℂ C).comp f := by
    apply AlgHom.ext
    intro z
    apply tensor_eq_of_algebraicPoints hC
    intro q
    apply hC
    intro p
    have hs (a : WithConv (C →ₐ[ℂ] ℂ)) : F a = WithConv.toConv (a.ofConv.comp f) :=
      WithConv.ofConv_injective (hF a)
    have hmul : (WithConv.toConv (p.comp f) * WithConv.toConv (q.comp f)).ofConv z =
        (WithConv.toConv p * WithConv.toConv q).ofConv (f z) := by
      rw [← hs (WithConv.toConv p), ← hs (WithConv.toConv q), ← map_mul F]
      exact DFunLike.congr_fun (hF (WithConv.toConv p * WithConv.toConv q)) z
    change p (LinearMap.tensorComponent q.toLinearMap
      (TensorProduct.map f.toLinearMap f.toLinearMap (Bialgebra.comulAlgHom ℂ B z))) = _
    rw [LinearMap.tensorComponent_map]
    change (p.comp f) (LinearMap.tensorComponent (q.comp f).toLinearMap (Coalgebra.comul (R := ℂ) z)) =
      p (LinearMap.tensorComponent q.toLinearMap (Coalgebra.comul (R := ℂ) (f z)))
    rw [← coordinatePoint_mul_tensorComponent (p.comp f) (q.comp f) z,
      ← coordinatePoint_mul_tensorComponent p q (f z)]
    exact hmul
  exact BialgEquiv.ofAlgEquiv E h₁ hΔ

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {A B g d d' : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing d] [LieAlgebra ℂ d] [LieRing d'] [LieAlgebra ℂ d']
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B d} [L.Presentation] {L' : GKCoordinates B d'} [L'.Presentation]

local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)

/-- Parabolic compact equivariance may be tested on a separating family
of points of the inducing compact subgroup. -/
theorem intertwinesRestriction_iff_inducingPoints
    (hB : AlgebraicPointsSeparate B) (r : A →ₐc[ℂ] B) (j : d →ₗ⁅ℂ⁆ g)
    {X : Representations.{u} P} {W : Representations.{u} L} (f : X.V →ₗ[ℂ] W.V) :
    IntertwinesRestriction j r.toLinearMap X W f ↔
      (∀ x v, f (X.action (j x) v) = W.action x (f v)) ∧
      ∀ (q : B →ₐ[ℂ] ℂ) v,
        atPoint q W.coaction (f v) = f (atPoint (q.comp r.toAlgHom) X.coaction v) := by
  have he (q : B →ₐ[ℂ] ℂ) (v : X.V) :
      LinearMap.tensorComponent q.toLinearMap (TensorProduct.map f r.toLinearMap (X.coact v)) =
        f (atPoint (q.comp r.toAlgHom) X.coaction v) := by
    rw [LinearMap.tensorComponent_map] <;> rfl
  constructor
  · intro hf
    refine ⟨hf.1, fun q v ↦ ?_⟩
    change LinearMap.tensorComponent q.toLinearMap (W.coact (f v)) = _
    rw [show W.coact (f v) = TensorProduct.map f r.toLinearMap (X.coact v) from
      LinearMap.congr_fun hf.2 v, he]
  · rintro ⟨hLie, hpt⟩
    refine ⟨hLie, LinearMap.ext fun v ↦ ?_⟩
    apply tensor_eq_of_algebraicPoints hB
    intro q
    change atPoint q W.coaction (f v) =
      LinearMap.tensorComponent q.toLinearMap (TensorProduct.map f r.toLinearMap (X.coact v))
    rw [he, hpt]

/-- Translation by a compact point carries inducing evaluation to a
conjugate parabolic. The new compact subgroup is compared with the old
one by conjugation, and the compact point need not be central. -/
theorem intertwinesRestriction_translate_conjugate
    {B' : Type*} [CommRing B'] [Bialgebra ℂ B'] {L₁ : GKCoordinates B' d'} [L₁.Presentation]
    (hB : AlgebraicPointsSeparate B) (hB' : AlgebraicPointsSeparate B')
    (k : Points) {j : d →ₗ⁅ℂ⁆ g} {j' : d' →ₗ⁅ℂ⁆ g}
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] B')
    (p : d' →ₗ⁅ℂ⁆ d) (hp : ∀ x, atPoint k.ofConv P.adjoint (j' x) = j (p x))
    (κ : (B' →ₐ[ℂ] ℂ) → (B →ₐ[ℂ] ℂ))
    (hκ : ∀ q, k * WithConv.toConv (q.comp r'.toAlgHom) =
      WithConv.toConv ((κ q).comp r.toAlgHom) * k)
    {X : Representations.{u} P} {W : Representations.{u} L} {W' : Representations.{u} L₁}
    (U : W.V →ₗ[ℂ] W'.V)
    (hU : ∀ x z, U (W.action (p x) z) = W'.action x (U z))
    (hUk : ∀ q z, U (atPoint (κ q) W.coaction z) = atPoint q W'.coaction (U z))
    {f : X.V →ₗ[ℂ] W.V} (hf : IntertwinesRestriction j r.toLinearMap X W f) :
    IntertwinesRestriction j' r'.toLinearMap X W' (U.comp (f.comp (atPoint k.ofConv X.coaction))) := by
  have he := (intertwinesRestriction_iff_inducingPoints hB r j f).mp hf
  apply (intertwinesRestriction_iff_inducingPoints hB' r' j' _).mpr
  refine ⟨fun x v ↦ ?_, fun q v ↦ ?_⟩
  · change U (f (atPoint k.ofConv X.coaction (X.action (j' x) v))) =
      W'.action x (U (f (atPoint k.ofConv X.coaction v)))
    rw [X.atPoint_action, hp, he.1, hU]
  · change atPoint q W'.coaction (U (f (atPoint k.ofConv X.coaction v))) =
      U (f (atPoint k.ofConv X.coaction (atPoint (q.comp r'.toAlgHom) X.coaction v)))
    rw [← hUk, he.2, ← atPoint_convMul X.coaction
      (WithConv.toConv ((κ q).comp r.toAlgHom)) k, ← atPoint_convMul X.coaction k
      (WithConv.toConv (q.comp r'.toAlgHom)), hκ]

/-- Translate parabolic evaluation by a compact point and then apply the
isomorphism of inducing coefficients. The Lie embeddings are conjugate
in the direction from the new parabolic to the old one. -/
theorem intertwinesRestriction_translate_corestrict
    (k : Points)
    {j : d →ₗ⁅ℂ⁆ g} {j' : d' →ₗ⁅ℂ⁆ g} {r : A →ₗ[ℂ] B}
    (p : d' →ₗ⁅ℂ⁆ d) (hp : ∀ x, atPoint k.ofConv P.adjoint (j' x) = j (p x))
    {X : Representations.{u} P} {W : Representations.{u} L} {W' : Representations.{u} L'}
    (U : W.V →ₗ[ℂ] W'.V)
    (hU : ∀ x w, U (W.action (p x) w) = W'.action x (U w))
    (hUc : W'.coact.comp U = (U.rTensor B).comp W.coact)
    (hk : ∀ v : X.V, TensorProduct.map LinearMap.id r (X.coact (atPoint k.ofConv X.coaction v)) =
      TensorProduct.map (atPoint k.ofConv X.coaction) r (X.coact v))
    {f : X.V →ₗ[ℂ] W.V} (hf : IntertwinesRestriction j r X W f) :
    IntertwinesRestriction j' r X W' (U.comp (f.comp (atPoint k.ofConv X.coaction))) := by
  let ρ := atPoint k.ofConv X.coaction
  refine ⟨fun x v ↦ ?_, ?_⟩
  · change U (f (ρ (X.action (j' x) v))) = W'.action x (U (f (ρ v)))
    rw [show ρ (X.action (j' x) v) = X.action (j (p x)) (ρ v) from
      (X.atPoint_action k.ofConv (j' x) v).trans (by rw [hp x])]
    rw [hf.1, hU]
  · apply LinearMap.ext
    intro v
    change W'.coact (U (f (ρ v))) = TensorProduct.map (U.comp (f.comp ρ)) r (X.coact v)
    rw [show W'.coact (U (f (ρ v))) = U.rTensor B (W.coact (f (ρ v))) from
      LinearMap.congr_fun hUc (f (ρ v))]
    rw [show W.coact (f (ρ v)) = TensorProduct.map f r (X.coact (ρ v)) from
      LinearMap.congr_fun hf.2 (ρ v)]
    have h := congrArg (TensorProduct.map (U.comp f) (LinearMap.id : B →ₗ[ℂ] B)) (hk v)
    simpa only [ρ, LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.comp_assoc] using h

/-- A pair morphism commutes with compact translation, so two translated
evaluation identities, taken in inverse directions, cancel on composition. -/
theorem comp_evaluation_of_inverse_translations {X Y : Representations.{u} P} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (k : Points) (U : V ≃ₗ[ℂ] W) (F : X ⟶ Y) (G : Y ⟶ X)
    (e : X.V →ₗ[ℂ] V) (e' : Y.V →ₗ[ℂ] W)
    (hF : e'.comp (linearMap F) = U.toLinearMap.comp (e.comp (atPoint k.ofConv X.coaction)))
    (hG : e.comp (linearMap G) =
      U.symm.toLinearMap.comp (e'.comp (atPoint k⁻¹.ofConv Y.coaction))) :
    e.comp (linearMap (F ≫ G)) = e := by
  apply LinearMap.ext
  intro v
  have hn := atPoint_natural k⁻¹.ofConv (linearMap F) (morphism_intertwines F).2.symm v
  change e (linearMap G (linearMap F v)) = e v
  calc
    _ = U.symm (e' (atPoint k⁻¹.ofConv Y.coaction (linearMap F v))) :=
      LinearMap.congr_fun hG (linearMap F v)
    _ = U.symm (e' (linearMap F (atPoint k⁻¹.ofConv X.coaction v))) := by rw [hn]
    _ = U.symm (U (e (atPoint k.ofConv X.coaction (atPoint k⁻¹.ofConv X.coaction v)))) :=
      congrArg U.symm (LinearMap.congr_fun hF (atPoint k⁻¹.ofConv X.coaction v))
    _ = e v := by rw [U.symm_apply_apply, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne]

end ClassicalFPP.Representations

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour
open Representations

universe u

variable {A B g l l' : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l'] [LieAlgebra ℂ l']
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation] {L' : GKCoordinates B l'} [L'.Presentation]
  (N : NormalizedData P L) (N' : NormalizedData P L')
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
  (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z' : Representations.{u} L')

local notation "D" => N.parabolicData.parabolic
local notation "D'" => N'.parabolicData.parabolic
local notation "S" => ((N.parameterFunctor χ hP).obj Z)
local notation "S'" => ((N'.parameterFunctor χ' hP).obj Z')
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "W'" => pairCharacterTwist χ' (N'.inflationFunctor.obj Z')
local notation "ev" => N.parameterEvaluation hP χ Z
local notation "ev'" => N'.parameterEvaluation hP χ' Z'
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "r'" => N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

/-- The normalized half-density is invariant under conjugation of the
parabolic and its Levi projection kernel. -/
theorem halfDensity_eq_of_conjugate_kernel
    {B₁ l₁ : Type u} [CommRing B₁] [HopfAlgebra ℂ B₁] [LieRing l₁] [LieAlgebra ℂ l₁]
    {L₁ : GKCoordinates B₁ l₁} [L₁.Presentation] (N₁ : NormalizedData P L₁)
    (θ : g ≃ₗ⁅ℂ⁆ g) (p : N₁.parabolicData.parabolic ≃ₗ⁅ℂ⁆ D)
    (hp : ∀ x, θ x.val = (p x).val)
    (hker : ∀ x, N.parabolicData.projection (p x) = 0 ↔ N₁.parabolicData.projection x = 0)
    (X : N₁.parabolicData.parabolic) :
    N.halfDensity.differential (p X) = N₁.halfDensity.differential X := by
  let R := N.parabolicData
  let R₁ := N₁.parabolicData
  let j := θ.toLinearEquiv.toLinearMap.comp R₁.radicalEmbedding
  have h : LinearMap.range j = LinearMap.range R.radicalEmbedding := by
    rw [R.radical_range]
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      have hz : R₁.radicalEmbedding z ∈ LinearMap.range R₁.radicalEmbedding := ⟨z, rfl⟩
      rw [R₁.radical_range] at hz
      obtain ⟨y, hy, hy'⟩ := hz
      exact ⟨p y, (hker y).mpr hy, (hp y).symm.trans (congrArg θ hy')⟩
    · rintro ⟨y, hy, rfl⟩
      have hx : R₁.projection (p.symm y) = 0 := (hker _).mp (by simpa using hy)
      have hz : (p.symm y).val ∈ LinearMap.range R₁.radicalEmbedding := by
        rw [R₁.radical_range]
        exact ⟨p.symm y, hx, rfl⟩
      obtain ⟨z, hz⟩ := hz
      refine ⟨z, ?_⟩
      change θ (R₁.radicalEmbedding z) = y.val
      rw [hz, hp, p.apply_symm_apply]
  let E : R₁.radical.V ≃ₗ[ℂ] R.radical.V :=
    (LinearEquiv.ofInjective j (θ.injective.comp R₁.radical_injective)).trans
      ((LinearEquiv.ofEq _ _ h).trans (LinearEquiv.ofInjective _ R.radical_injective).symm)
  have hE (z : R₁.radical.V) : R.radicalEmbedding (E z) = θ (R₁.radicalEmbedding z) := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective _ R.radical_injective).apply_symm_apply
      ((LinearEquiv.ofEq _ _ h) ((LinearEquiv.ofInjective j
        (θ.injective.comp R₁.radical_injective)) z)))
  have he : E.conj (R₁.radical.action X) = R.radical.action (p X) := by
    ext y
    obtain ⟨z, rfl⟩ := E.surjective y
    apply R.radical_injective
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply, hE, R₁.radical_action,
      R.radical_action, hE, LieEquiv.map_lie, hp]
  letI := R.radical_finite
  letI := R₁.radical_finite
  rw [N.halfTrace, N₁.halfTrace, ← he, LinearMap.trace_conj']

/-- A change of frame by a compact element transports normalized
ordinary induction. The displayed identity fixes the isomorphism by
parabolic evaluation, including for conjugate compact subgroups with
different coordinate algebras. -/
theorem exists_parameterIso_of_compact_conjugacy
    {B₁ l₁ : Type u} [CommRing B₁] [HopfAlgebra ℂ B₁] [LieRing l₁] [LieAlgebra ℂ l₁]
    {L₁ : GKCoordinates B₁ l₁} [L₁.Presentation] (N₁ : NormalizedData P L₁)
    (χ₁ : PairCharacter N₁.parabolicData.parabolicPair) (Z₁ : Representations.{u} L₁)
    (hB : AlgebraicPointsSeparate B) (hB₁ : AlgebraicPointsSeparate B₁)
    (k : WithConv (A →ₐ[ℂ] ℂ)) (p : N₁.parabolicData.parabolic ≃ₗ⁅ℂ⁆ D)
    (hp : ∀ x, atPoint k.ofConv P.adjoint x.val = (p x).val)
    (κ : (B₁ →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ))
    (hκ : ∀ q, k * WithConv.toConv (q.comp N₁.parabolicData.compact.coordinate.toAlgHom) =
      WithConv.toConv ((κ q).comp N.parabolicData.compact.coordinate.toAlgHom) * k)
    (U : (W).V ≃ₗ[ℂ] (pairCharacterTwist χ₁ (N₁.inflationFunctor.obj Z₁)).V)
    (hU : ∀ x w, U ((W).action (p x) w) =
      (pairCharacterTwist χ₁ (N₁.inflationFunctor.obj Z₁)).action x (U w))
    (hUk : ∀ q w, U (atPoint (κ q) (W).coaction w) =
      atPoint q (pairCharacterTwist χ₁ (N₁.inflationFunctor.obj Z₁)).coaction (U w)) :
    ∃ E : (S) ≅ (N₁.parameterFunctor χ₁ hP).obj Z₁,
      (N₁.parameterEvaluation hP χ₁ Z₁).comp (linearMap E.hom) =
        U.toLinearMap.comp ((ev).comp (atPoint k.ofConv (S).coaction)) := by
  let V := pairCharacterTwist χ₁ (N₁.inflationFunctor.obj Z₁)
  let Y := (N₁.parameterFunctor χ₁ hP).obj Z₁
  let ev₁ := N₁.parameterEvaluation hP χ₁ Z₁
  let r₀ := N.parabolicData.compact.coordinate
  let r₁ := N₁.parabolicData.compact.coordinate
  have hp₁ (x : D) : atPoint k⁻¹.ofConv P.adjoint x.val = (p.symm x).val := by
    calc
      _ = atPoint k⁻¹.ofConv P.adjoint (p (p.symm x)).val := by rw [p.apply_symm_apply]
      _ = (p.symm x).val := by rw [← hp (p.symm x), ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  have hκ₁ (q : B →ₐ[ℂ] ℂ) : k⁻¹ * WithConv.toConv (q.comp r₀.toAlgHom) =
      WithConv.toConv ((κ.symm q).comp r₁.toAlgHom) * k⁻¹ := by
    let a := WithConv.toConv (q.comp r₀.toAlgHom)
    let b := WithConv.toConv ((κ.symm q).comp r₁.toAlgHom)
    have h : k * b = a * k := by simpa only [a, b, κ.apply_symm_apply] using hκ (κ.symm q)
    calc
      k⁻¹ * a = k⁻¹ * (a * k) * k⁻¹ := by simp [mul_assoc]
      _ = k⁻¹ * (k * b) * k⁻¹ := by rw [h]
      _ = b * k⁻¹ := by rw [← mul_assoc k⁻¹ k b, inv_mul_cancel, one_mul]
  have hU₁ (x : D) (v : V.V) : U.symm (V.action (p.symm x) v) = (W).action x (U.symm v) := by
    apply U.injective
    simpa only [U.apply_symm_apply, p.apply_symm_apply] using
      (hU (p.symm x) (U.symm v)).symm
  have hUk₁ (q : B →ₐ[ℂ] ℂ) (v : V.V) : U.symm (atPoint (κ.symm q) V.coaction v) =
      atPoint q (W).coaction (U.symm v) := by
    apply U.injective
    simpa only [U.apply_symm_apply, κ.apply_symm_apply] using (hUk (κ.symm q) (U.symm v)).symm
  have he := N.parameterEvaluation_intertwinesRestriction hP χ Z
  have he₁ := N₁.parameterEvaluation_intertwinesRestriction hP χ₁ Z₁
  have hf := intertwinesRestriction_translate_conjugate hB hB₁ k
    (j' := N₁.parabolicData.parabolic.incl) r₀ r₁ p.toLieHom hp κ hκ
    U.toLinearMap hU hUk he
  have hg := intertwinesRestriction_translate_conjugate hB₁ hB k⁻¹
    (j' := N.parabolicData.parabolic.incl) r₁ r₀ p.symm.toLieHom hp₁
    κ.symm hκ₁ U.symm.toLinearMap hU₁ hUk₁ he₁
  obtain ⟨f, ⟨hf₁, hf₂⟩, _⟩ := N₁.parameterEvaluation_existsUnique_lift hP χ₁ Z₁ (S) _ hf
  obtain ⟨g, ⟨hg₁, hg₂⟩, _⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z Y _ hg
  let F : (S) ⟶ Y := ofMap f hf₁
  let G : Y ⟶ (S) := ofMap g hg₁
  obtain ⟨_, _, uniq⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z (S) ev he
  obtain ⟨_, _, uniq₁⟩ := N₁.parameterEvaluation_existsUnique_lift hP χ₁ Z₁ Y ev₁ he₁
  have hFG := comp_evaluation_of_inverse_translations k U F G ev ev₁ hf₂ hg₂
  have hf₃ : ev₁.comp (linearMap F) =
      U.toLinearMap.comp ((ev).comp (atPoint k.ofConv (S).coaction)) := hf₂
  have hGF := comp_evaluation_of_inverse_translations k⁻¹ U.symm G F ev₁ ev hg₂
    (by rw [inv_inv, LinearEquiv.symm_symm]; exact hf₃)
  refine ⟨⟨F, G, ?_, ?_⟩, hf₂⟩
  · exact hom_ext ((uniq _ ⟨morphism_intertwines (F ≫ G), hFG⟩).trans
      (uniq _ ⟨intertwines_id (S), LinearMap.comp_id ev⟩).symm)
  · exact hom_ext ((uniq₁ _ ⟨morphism_intertwines (G ≫ F), hGF⟩).trans
      (uniq₁ _ ⟨intertwines_id Y, LinearMap.comp_id ev₁⟩).symm)

/-- The comparison needs only the untwisted coefficient equivalence
and equality of the two continuous differentials. The normalized
half-densities agree by conjugacy of the radicals. -/
theorem exists_parameterIso_of_compact_conjugacy_normalized
    {B₁ l₁ : Type u} [CommRing B₁] [HopfAlgebra ℂ B₁] [LieRing l₁] [LieAlgebra ℂ l₁]
    {L₁ : GKCoordinates B₁ l₁} [L₁.Presentation] (N₁ : NormalizedData P L₁)
    (χ₁ : PairCharacter N₁.parabolicData.parabolicPair) (Z₁ : Representations.{u} L₁)
    (hB : AlgebraicPointsSeparate B) (hB₁ : AlgebraicPointsSeparate B₁)
    (k : WithConv (A →ₐ[ℂ] ℂ)) (p : N₁.parabolicData.parabolic ≃ₗ⁅ℂ⁆ D)
    (hp : ∀ x, atPoint k.ofConv P.adjoint x.val = (p x).val)
    (κ : (B₁ →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ))
    (hκ : ∀ q, k * WithConv.toConv (q.comp N₁.parabolicData.compact.coordinate.toAlgHom) =
      WithConv.toConv ((κ q).comp N.parabolicData.compact.coordinate.toAlgHom) * k)
    (U : Z.V ≃ₗ[ℂ] Z₁.V) (hχ : (χ.value : B) = 1) (hχ₁ : (χ₁.value : B₁) = 1)
    (hUk : ∀ q z, U (atPoint (κ q) Z.coaction z) = atPoint q Z₁.coaction (U z))
    (hZ : ∀ x z, U (Z.action (N.parabolicData.projection (p x)) z) =
      Z₁.action (N₁.parabolicData.projection x) (U z))
    (hker : ∀ x, N.parabolicData.projection (p x) = 0 ↔ N₁.parabolicData.projection x = 0)
    (hχd : ∀ x, χ.differential (p x) = χ₁.differential x) :
    ∃ E : (S) ≅ (N₁.parameterFunctor χ₁ hP).obj Z₁,
      (N₁.parameterEvaluation hP χ₁ Z₁).comp (linearMap E.hom) =
        U.toLinearMap.comp ((ev).comp (atPoint k.ofConv (S).coaction)) := by
  let a : g ≃ₗ[ℂ] g :=
    { atPoint k.ofConv P.adjoint with
      invFun := atPoint k⁻¹.ofConv P.adjoint
      left_inv := fun x ↦ by
        change atPoint k⁻¹.ofConv P.adjoint (atPoint k.ofConv P.adjoint x) = x
        rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
      right_inv := fun x ↦ by
        change atPoint k.ofConv P.adjoint (atPoint k⁻¹.ofConv P.adjoint x) = x
        rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne] }
  have hLie (x y : g) : a ⁅x, y⁆ = ⁅a x, a y⁆ := by
    exact atPoint_lie k.ofConv P.adjoint hP x y
  let θ : g ≃ₗ⁅ℂ⁆ g :=
    { a with map_lie' := fun {x y} ↦ hLie x y }
  have hpθ (x : N₁.parabolicData.parabolic) : θ x.val = (p x).val := hp x
  have hD := N.halfDensity_eq_of_conjugate_kernel N₁ θ p hpθ hker
  apply N.exists_parameterIso_of_compact_conjugacy hP χ Z N₁ χ₁ Z₁ hB hB₁ k p hp κ hκ U
  · intro x z
    let z₀ : Z.V := z
    let z₁ : Z₁.V := U z₀
    let s : ℂ := N.halfDensity.differential (p x) + χ.differential (p x)
    let t : ℂ := N₁.halfDensity.differential x + χ₁.differential x
    let v : Z.V := Z.action (N.parabolicData.projection (p x)) z₀
    let w : Z₁.V := Z₁.action (N₁.parabolicData.projection x) z₁
    have hs : U ((W).action (p x) z₀) = U (v + s • z₀) :=
      congrArg (fun y : Z.V ↦ U y) (N.parameterFibre_action χ Z (p x) z₀)
    have ht : (pairCharacterTwist χ₁ (N₁.inflationFunctor.obj Z₁)).action x z₁ = w + t • z₁ :=
      N₁.parameterFibre_action χ₁ Z₁ x z₁
    have hv : U v = w := hZ x z₀
    have hst : s = t := congrArg₂ (· + ·) (hD x) (hχd x)
    exact hs.trans ((by rw [map_add, map_smul, hv, hst] : U (v + s • z₀) = w + t • z₁).trans ht.symm)
  · intro q z
    have hs := N.parameterFibre_coaction_eq χ Z hχ
    have ht := N₁.parameterFibre_coaction_eq χ₁ Z₁ hχ₁
    calc
      _ = U (atPoint (κ q) Z.coaction z) :=
        congrArg (fun c ↦ U (atPoint (κ q) c z)) hs
      _ = atPoint q Z₁.coaction (U z) := hUk q z
      _ = _ := congrArg (fun c ↦ atPoint q c (U z)) ht.symm

/-- Ordinary algebraic induction carries conjugate normalized data to
isomorphic joint modules. For opposite symplectic parabolics, the compact
point is the symplectic matrix `J`, and `p` is the restriction of its
adjoint action. The displayed equation specifies the actual comparison
on parabolic evaluations. -/
theorem exists_parameterIso_of_restricted_conjugacy
    (k : WithConv (A →ₐ[ℂ] ℂ)) (hr : r = r') (p : D' ≃ₗ⁅ℂ⁆ D)
    (hp : ∀ x, atPoint k.ofConv P.adjoint x.val = (p x).val)
    (U : (W).V ≃ₗ[ℂ] (W').V)
    (hU : ∀ x w, U ((W).action (p x) w) = (W').action x (U w))
    (hUc : (W').coact.comp U.toLinearMap = (U.toLinearMap.rTensor B).comp (W).coact)
    (hk : ∀ (X : Representations.{u} P) v,
      TensorProduct.map LinearMap.id r (X.coact (atPoint k.ofConv X.coaction v)) =
      TensorProduct.map (atPoint k.ofConv X.coaction) r (X.coact v)) :
    ∃ E : (S) ≅ (S'), (ev').comp (linearMap E.hom) =
      U.toLinearMap.comp ((ev).comp (atPoint k.ofConv (S).coaction)) := by
  have hk' (X : Representations.{u} P) (v : X.V) :
      TensorProduct.map LinearMap.id r (X.coact (atPoint k⁻¹.ofConv X.coaction v)) =
      TensorProduct.map (atPoint k⁻¹.ofConv X.coaction) r (X.coact v) := by
    let a := atPoint k.ofConv X.coaction
    let b := atPoint k⁻¹.ofConv X.coaction
    have h : b.comp a = LinearMap.id := by
      ext z
      change atPoint k⁻¹.ofConv X.coaction (atPoint k.ofConv X.coaction z) = z
      rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
    have hab : a (b v) = v := by
      dsimp [a, b]
      rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
    have h₀ :
        TensorProduct.map LinearMap.id r (X.coact (a (b v))) =
          TensorProduct.map a r (X.coact (b v)) := hk X (b v)
    have he := congrArg (b.rTensor B) h₀
    rw [hab] at he
    simpa only [LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.comp_id,
      LinearMap.id_comp, h] using he.symm
  have hp' (x : D) : atPoint k⁻¹.ofConv P.adjoint x.val = (p.symm x).val := by
    calc
      _ = atPoint k⁻¹.ofConv P.adjoint (p (p.symm x)).val := by rw [p.apply_symm_apply]
      _ = (p.symm x).val := by rw [← hp (p.symm x), ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  have hU' (x : D) (y : (W').V) : U.symm ((W').action (p.symm x) y) =
      (W).action x (U.symm y) := by
    apply U.injective
    simpa only [U.apply_symm_apply, p.apply_symm_apply] using
      (hU (p.symm x) (U.symm y)).symm
  have hUc' : (W).coact.comp U.symm.toLinearMap =
      (U.symm.toLinearMap.rTensor B).comp (W').coact := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := U.surjective y
    have he := LinearMap.congr_fun hUc x
    change (W').coact (U x) = U.toLinearMap.rTensor B ((W).coact x) at he
    change (W).coact (U.symm (U x)) = U.symm.toLinearMap.rTensor B ((W').coact (U x))
    rw [U.symm_apply_apply, he, ← LinearMap.rTensor_comp_apply]
    rw [show U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id from
      LinearMap.ext U.symm_apply_apply]
    simp
  have he := N.parameterEvaluation_intertwinesRestriction hP χ Z
  have he' := N'.parameterEvaluation_intertwinesRestriction hP χ' Z'
  have he'_restricted : IntertwinesRestriction N'.parabolicData.parabolic.incl r (S') (W') (ev') := by
    rw [hr]
    exact he'
  have hf := intertwinesRestriction_translate_corestrict k
    (j' := N'.parabolicData.parabolic.incl) p.toLieHom hp U.toLinearMap hU hUc (hk _) he
  have hg := intertwinesRestriction_translate_corestrict k⁻¹
    (j' := N.parabolicData.parabolic.incl) p.symm.toLieHom hp'
    U.symm.toLinearMap hU' hUc' (hk' _) he'_restricted
  obtain ⟨f, ⟨hf₁, hf₂⟩, _⟩ := N'.parameterEvaluation_existsUnique_lift hP χ' Z' (S) _
    ⟨hf.1, hf.2.trans (congrArg (fun u ↦
      (TensorProduct.map (U.toLinearMap.comp ((ev).comp (atPoint k.ofConv (S).coaction))) u).comp
        (S).coact) hr)⟩
  obtain ⟨m, ⟨hg₁, hg₂⟩, _⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z (S') _ hg
  let F : (S) ⟶ (S') := ofMap f hf₁
  let G : (S') ⟶ (S) := ofMap m hg₁
  obtain ⟨_, _, uniq⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z (S) ev he
  obtain ⟨_, _, uniq'⟩ := N'.parameterEvaluation_existsUnique_lift hP χ' Z' (S') ev' he'
  have hFG := comp_evaluation_of_inverse_translations k U F G ev ev' hf₂ hg₂
  have hGF := comp_evaluation_of_inverse_translations k⁻¹ U.symm G F ev' ev hg₂
    (by
      rw [inv_inv, LinearEquiv.symm_symm]
      exact hf₂)
  refine ⟨⟨F, G, ?_, ?_⟩, hf₂⟩
  · exact hom_ext ((uniq _ ⟨morphism_intertwines (F ≫ G), hFG⟩).trans
      (uniq _ ⟨intertwines_id (S), LinearMap.comp_id ev⟩).symm)
  · exact hom_ext ((uniq' _ ⟨morphism_intertwines (G ≫ F), hGF⟩).trans
      (uniq' _ ⟨intertwines_id (S'), LinearMap.comp_id ev'⟩).symm)

theorem exists_parameterIso_of_central_conjugacy
    (hA : AlgebraicPointsSeparate A) (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk : ∀ q, k * q = q * k) (hr : r = r') (p : D' ≃ₗ⁅ℂ⁆ D)
    (hp : ∀ x, atPoint k.ofConv P.adjoint x.val = (p x).val)
    (U : (W).V ≃ₗ[ℂ] (W').V)
    (hU : ∀ x w, U ((W).action (p x) w) = (W').action x (U w))
    (hUc : (W').coact.comp U.toLinearMap = (U.toLinearMap.rTensor B).comp (W).coact) :
    ∃ E : (S) ≅ (S'), (ev').comp (linearMap E.hom) =
      U.toLinearMap.comp ((ev).comp (atPoint k.ofConv (S).coaction)) := by
  apply N.exists_parameterIso_of_restricted_conjugacy N' hP χ Z χ' Z' k hr p hp U hU hUc
  intro X v
  have hc := congrArg (TensorProduct.map (LinearMap.id : X.V →ₗ[ℂ] X.V) r)
    (LinearMap.congr_fun (centralPoint_colinear hA k hk X.coaction).symm v)
  simpa only [LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.comp_id,
    LinearMap.id_comp, LinearMap.comp_apply] using hc

end ClassicalFPP.OrdinaryInduction.NormalizedData
