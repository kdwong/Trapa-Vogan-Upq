import ClassicalFPP.PointRepresentation

noncomputable section

open WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

section TensorComponents

variable {M N U₁ U₂ I₁ I₂ : Type*}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup U₂] [Module ℂ U₂]

/-- A separating family of linear functionals separates the second
factor of a tensor product. -/
theorem tensor_eq_of_separating_functionals (q : I₂ → N →ₗ[ℂ] ℂ)
    (hq : ∀ a b : N, (∀ j, q j a = q j b) → a = b)
    {x y : M ⊗[ℂ] N}
    (h : ∀ j, LinearMap.tensorComponent (q j) x = LinearMap.tensorComponent (q j) y) : x = y := by
  let c := TensorProduct.comm ℂ M N
  apply c.injective
  apply CompactHecke.tensor_eq_of_components
  intro f
  apply hq
  intro j
  have he (z : M ⊗[ℂ] N) :
      q j (LinearMap.tensorComponent f (c z)) =
        f (LinearMap.tensorComponent (q j) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul m n => simp [c, LinearMap.tensorComponent_tmul, mul_comm]
  rw [he, he, h j]

/-- A tensor lies in the tensor product of two specified subspaces if
its contractions against separating families lie in the corresponding
subspaces. -/
theorem exists_tensor_preimage_of_separating_components
    (i : U₁ →ₗ[ℂ] M) (j : U₂ →ₗ[ℂ] N) (hi : Function.Injective i) (hj : Function.Injective j)
    (p : I₁ → M →ₗ[ℂ] ℂ) (q : I₂ → N →ₗ[ℂ] ℂ)
    (hp : ∀ x y : M, (∀ a, p a x = p a y) → x = y)
    (hq : ∀ x y : N, (∀ a, q a x = q a y) → x = y)
    (z : M ⊗[ℂ] N)
    (h₁ : ∀ a, LinearMap.tensorComponent (q a) z ∈ LinearMap.range i)
    (h₂ : ∀ a, LinearMap.tensorComponent (p a) (TensorProduct.comm ℂ M N z) ∈ LinearMap.range j) :
    ∃ t, TensorProduct.map i j t = z := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨s, hs⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have hfix₁ : TensorProduct.map (i.comp r) LinearMap.id z = z := by
    apply tensor_eq_of_separating_functionals q hq
    intro a
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.comp_apply]
    obtain ⟨u, hu⟩ := h₁ a
    rw [← hu]
    exact congrArg i (LinearMap.congr_fun hr u)
  have hfix₂ : TensorProduct.map LinearMap.id (j.comp s) z = z := by
    apply (TensorProduct.comm ℂ M N).injective
    rw [← TensorProduct.map_comm]
    apply tensor_eq_of_separating_functionals p hp
    intro a
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.comp_apply]
    obtain ⟨u, hu⟩ := h₂ a
    rw [← hu]
    exact congrArg j (LinearMap.congr_fun hs u)
  refine ⟨TensorProduct.map r s z, ?_⟩
  calc
    TensorProduct.map i j (TensorProduct.map r s z) =
        TensorProduct.map (i.comp r) (j.comp s) z := TensorProduct.map_map i j r s z
    _ = TensorProduct.map (i.comp r) LinearMap.id
        (TensorProduct.map LinearMap.id (j.comp s) z) := by
      rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
    _ = z := by rw [hfix₂, hfix₁]

/-- Evaluation at an index followed by a coefficient functional separates
finitely supported functions. -/
theorem finsupp_components_separate (x y : I₁ →₀ M)
    (h : ∀ a : I₁ × Module.Dual ℂ M,
      (a.2.comp (Finsupp.lapply a.1)) x = (a.2.comp (Finsupp.lapply a.1)) y) : x = y := by
  apply Finsupp.ext
  intro a
  let b := Module.Free.chooseBasis ℂ M
  apply b.repr.injective
  ext k
  exact h (a, b.coord k)

end TensorComponents

variable {B U V ι : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- A family of algebraic points separates elements of the coordinate algebra. -/
def SeparatingPointFamily (p : ι → B →ₐ[ℂ] ℂ) : Prop :=
  ∀ a b : B, (∀ i, p i a = p i b) → a = b

theorem tensor_eq_of_separatingPoints (p : ι → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
    {x y : V ⊗[ℂ] B}
    (h : ∀ i, LinearMap.tensorComponent (p i).toLinearMap x =
      LinearMap.tensorComponent (p i).toLinearMap y) : x = y := by
  exact tensor_eq_of_separating_functionals (fun i ↦ (p i).toLinearMap) hp h

theorem colinear_of_separatingPoints (p : ι → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
    {c : TauCeti.Comodule ℂ B U} {d : TauCeti.Comodule ℂ B V} (f : U →ₗ[ℂ] V)
    (hf : ∀ i u, f (atPoint (p i) c u) = atPoint (p i) d (f u)) :
    f.rTensor B ∘ₗ c.coact = d.coact ∘ₗ f := by
  apply LinearMap.ext
  intro u
  apply tensor_eq_of_separatingPoints p hp
  intro i
  change LinearMap.tensorComponent (p i).toLinearMap
    (TensorProduct.map f LinearMap.id (c.coact u)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact hf i u

def subcomoduleOfSeparatingPoints (p : ι → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
    (c : TauCeti.Comodule ℂ B V) (S : Submodule ℂ V)
    (hS : ∀ i v, v ∈ S → atPoint (p i) c v ∈ S) :
    letI := c
    TauCeti.Subcomodule ℂ B V := by
  letI := c
  refine TauCeti.Subcomodule.ofSubmodule S fun v hv ↦ ?_
  have hex : Function.Exact S.subtype S.mkQ := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mkQ]
  apply (Module.Flat.rTensor_exact B hex (c.coact v)).mp
  apply tensor_eq_of_separatingPoints p hp
  intro i
  change LinearMap.tensorComponent (p i).toLinearMap
      (TensorProduct.map S.mkQ LinearMap.id (c.coact v)) =
    LinearMap.tensorComponent (p i).toLinearMap 0
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero]
  exact Submodule.Quotient.mk_eq_zero S |>.mpr (hS i v hv)

variable {K : Type*} [Group K] (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)

/-- Restriction to separating points preserves and reflects rational intertwining maps. -/
def restrictionHomEquiv (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V) :
    letI := c
    letI := d
    TauCeti.Comodule.Hom ℂ B U V ≃ₗ[ℂ]
      Representation.IntertwiningMap ((pointRepresentation c).comp ε) ((pointRepresentation d).comp ε) := by
  letI := c
  letI := d
  exact
    { toFun := fun f ↦ ⟨f.toLinearMap, fun k ↦ LinearMap.ext fun u ↦
        (atPoint_natural (ε k).ofConv f.toLinearMap f.map_coact u).symm⟩
      invFun := fun f ↦ ⟨f.toLinearMap,
        colinear_of_separatingPoints (fun k ↦ (ε k).ofConv) hε f.toLinearMap
          (fun k u ↦ f.isIntertwining _ _ k u)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

def restrictionSubrepresentationOrderIso (c : TauCeti.Comodule ℂ B V) :
    letI := c
    TauCeti.Subcomodule ℂ B V ≃o Subrepresentation ((pointRepresentation c).comp ε) := by
  letI := c
  exact
    { toFun := fun S ↦ ⟨S.toSubmodule, fun k _ hv ↦
        S.rid_lTensor_coact_mem (ε k).ofConv.toLinearMap hv⟩
      invFun := fun S ↦ subcomoduleOfSeparatingPoints (fun k ↦ (ε k).ofConv) hε c S.toSubmodule
        (fun k _ hv ↦ S.apply_mem_toSubmodule k hv)
      left_inv := fun _ ↦ TauCeti.Subcomodule.ext fun _ ↦ Iff.rfl
      right_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }

include hε in
theorem restriction_irreducible (c : TauCeti.Comodule ℂ B V)
    (hs : letI := c
      Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤) :
    Representation.IsIrreducible ((pointRepresentation c).comp ε) := by
  let := c
  let := hs.1
  have hB : AlgebraicPointsSeparate B := fun a b h ↦ hε a b fun k ↦ h (ε k).ofConv
  let E := (pointSubrepresentationOrderIso hB c).symm.trans
    (restrictionSubrepresentationOrderIso ε hε c)
  exact (OrderIso.isSimpleOrder_iff E).mp (pointRepresentation_irreducible hB c hs.2)

variable [TopologicalSpace K]

/-- Continuity of coordinate functions implies continuity of every orbit in a normed comodule. -/
theorem continuous_restriction_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hc : ∀ a : B, Continuous fun k ↦ (ε k).ofConv a)
    (c : TauCeti.Comodule ℂ B E) (v : E) :
    Continuous fun k ↦ ((pointRepresentation c).comp ε) k v := by
  change Continuous fun k ↦ LinearMap.tensorComponent (ε k).ofConv.toLinearMap (c.coact v)
  generalize c.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (continuous_const : Continuous fun _ : K ↦ (0 : E))
  | add x y hx hy =>
    apply (hx.add hy).congr
    intro k
    exact (map_add (LinearMap.tensorComponent (ε k).ofConv.toLinearMap) x y).symm
  | tmul v a =>
    apply ((hc a).smul (continuous_const : Continuous fun _ : K ↦ v)).congr
    intro k
    exact (LinearMap.tensorComponent_tmul (ε k).ofConv.toLinearMap v a).symm

end ClassicalFPP.RationalComodule
