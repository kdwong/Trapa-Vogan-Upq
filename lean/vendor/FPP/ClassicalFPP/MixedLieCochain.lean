import ClassicalFPP.ExteriorVolumeDuality
import ClassicalFPP.LieCochainFiltration

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W N T V : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]

variable (i : N →ₗ[ℂ] W) (j : T →ₗ[ℂ] W) (a c : ℕ)

/-- Restriction to two ordered blocks of arguments, with the second block
regarded as an exterior-power argument of the coefficient. -/
def mixedCochainRestriction :
    Cochain W V (a + c) →ₗ[ℂ] Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V) a where
  toFun f :=
    ((wedgeProduct.compr₂ (exteriorPower.alternatingMapLinearEquiv f)).compl₁₂
      (exteriorPower.map a i) (exteriorPower.map c j)).compAlternatingMap (exteriorPower.ιMulti ℂ a)
  map_add' f g := by
    apply AlternatingMap.ext
    intro v
    apply LinearMap.ext
    intro w
    change exteriorPower.alternatingMapLinearEquiv (f + g) _ =
      exteriorPower.alternatingMapLinearEquiv f _ + exteriorPower.alternatingMapLinearEquiv g _
    rw [map_add, LinearMap.add_apply]
  map_smul' r f := by
    apply AlternatingMap.ext
    intro v
    apply LinearMap.ext
    intro w
    change exteriorPower.alternatingMapLinearEquiv (r • f) _ =
      r • exteriorPower.alternatingMapLinearEquiv f _
    rw [map_smul, LinearMap.smul_apply]

theorem mixedCochainRestriction_apply (f : Cochain W V (a + c))
    (v : Fin a → N) (w : Fin c → T) :
    mixedCochainRestriction i j a c f v (exteriorPower.ιMulti ℂ c w) =
      f (Fin.append (i ∘ v) (j ∘ w)) := by
  change exteriorPower.alternatingMapLinearEquiv f
    (wedgeProduct (exteriorPower.map a i (exteriorPower.ιMulti ℂ a v))
      (exteriorPower.map c j (exteriorPower.ιMulti ℂ c w))) = _
  rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
  have h : wedgeProduct (exteriorPower.ιMulti ℂ a (i ∘ v)) (exteriorPower.ιMulti ℂ c (j ∘ w)) =
      exteriorPower.ιMulti ℂ (a + c) (Fin.append (i ∘ v) (j ∘ w)) := by
    apply Subtype.ext
    exact ExteriorAlgebra.ιMulti_mul_ιMulti (R := ℂ) _ _
  rw [h, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

theorem mixedCochainRestriction_exterior_apply (f : Cochain W V (a + c))
    (x : ⋀[ℂ]^a N) (y : ⋀[ℂ]^c T) :
    exteriorPower.alternatingMapLinearEquiv (mixedCochainRestriction i j a c f) x y =
      exteriorPower.alternatingMapLinearEquiv f
        (wedgeProduct (exteriorPower.map a i x) (exteriorPower.map c j y)) := by
  let g := (wedgeProduct.compr₂ (exteriorPower.alternatingMapLinearEquiv f)).compl₁₂
    (exteriorPower.map a i) (exteriorPower.map c j)
  have hg : exteriorPower.alternatingMapLinearEquiv.symm g =
      mixedCochainRestriction i j a c f := by
    apply AlternatingMap.ext
    intro v
    exact exteriorPower.alternatingMapLinearEquiv_symm_apply g v
  rw [← hg, LinearEquiv.apply_symm_apply]
  rfl

/-- Insertion into the first block commutes with mixed restriction. -/
theorem insert_mixedCochainRestriction (x : N) (f : Cochain W V (a + 1 + c)) :
    insert x (mixedCochainRestriction i j (a + 1) c f) =
      mixedCochainRestriction i j a c
        (insert (i x) (f.domDomCongr (finCongr (Nat.add_right_comm a 1 c)))) := by
  apply AlternatingMap.ext
  intro v
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  change mixedCochainRestriction i j (a + 1) c f (Fin.cons x v) (exteriorPower.ιMulti ℂ c w) =
    mixedCochainRestriction i j a c _ v (exteriorPower.ιMulti ℂ c w)
  rw [mixedCochainRestriction_apply, mixedCochainRestriction_apply]
  have hv : i ∘ Fin.cons x v = Fin.cons (i x) (i ∘ v) := by
    funext k
    refine Fin.cases ?_ (fun l ↦ ?_) k <;> simp
  rw [hv, Fin.append_cons]
  rfl

theorem mixedCochainRestriction_eq_zero
    (L : Submodule ℂ W) (hi : ∀ x, i x ∈ L) {f : Cochain W V (a + c)}
    (hf : f ∈ transverseCochainFiltration L (a + c) (c + 1)) :
    mixedCochainRestriction i j a c f = 0 := by
  apply AlternatingMap.ext
  intro v
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  change mixedCochainRestriction i j a c f v (exteriorPower.ιMulti ℂ c w) = 0
  rw [mixedCochainRestriction_apply]
  exact hf _ (Nat.lt_succ_of_le (outsideCount_append_le_right L _ _ (fun k ↦ hi (v k))))

/-- Mixed restriction descends to the successive quotient of the transverse
filtration when the first block lies in the filtered subspace. -/
def transverseCochainGradeRestriction (L : Submodule ℂ W) (hi : ∀ x, i x ∈ L) :
    (transverseCochainFiltration (V := V) L (a + c) c ⧸
      (transverseCochainFiltration L (a + c) (c + 1)).comap
        (transverseCochainFiltration L (a + c) c).subtype) →ₗ[ℂ]
      Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V) a :=
  Submodule.liftQ _ ((mixedCochainRestriction i j a c).comp
    (transverseCochainFiltration L (a + c) c).subtype)
    (fun f hf ↦ mixedCochainRestriction_eq_zero i j a c L hi (f := f.val) hf)

end ClassicalFPP.LieCochain
