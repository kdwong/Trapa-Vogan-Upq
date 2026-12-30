import Upq.PositiveSpectrum

/-! # Lemma 6.3, the product of three nonnegative operators -/

noncomputable section
namespace Upq.Hermitian
open LinearMap
open scoped InnerProductSpace
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {A B C T : Module.End ℂ V}

/-- The quotient by the radical intertwines T with a symmetric map.
The map on the quotient does not depend on a choice of section. -/
theorem descend (ha : A.IsSymmetric) (hs : (A*T).IsSymmetric) (F : V →ₗ[ℂ] W)
    (hf : Function.Surjective F) (he : ∀ x y, ⟪F x,F y⟫_ℂ = ⟪A x,y⟫_ℂ) :
    ∃ K : Module.End ℂ W, K.IsSymmetric ∧ ∀ x, K (F x) = F (T x) := by
  have ht (x y) : ⟪F (T x),F y⟫_ℂ = ⟪F x,F (T y)⟫_ℂ := by
    rw [he,he,ha x]
    exact hs x y
  obtain ⟨s,h⟩ := F.exists_rightInverse_of_surjective (range_eq_top.mpr hf)
  let K := F ∘ₗ T ∘ₗ s
  have hj (x : V) : K (F x) = F (T x) := by
    apply ext_inner_right ℂ
    intro w
    obtain ⟨y,rfl⟩ := hf w
    have hi : F (s (F x)) = F x := LinearMap.congr_fun h _
    change ⟪F (T (s (F x))),F y⟫_ℂ = _
    rw [ht,hi,ht]
  refine ⟨K,?_,hj⟩
  intro u v
  obtain ⟨x,rfl⟩ := hf u
  obtain ⟨y,rfl⟩ := hf v
  rw [hj,hj,ht]

variable [FiniteDimensional ℂ V]

theorem positive_of_gram_regular (ha : A.IsPositive) (hs : (A*T).IsSymmetric)
    (ht : RegularBelow T) : (A*T).IsPositive := by
  obtain ⟨n,F,he⟩ := gram ha
  have hf : Function.Surjective F.rangeRestrict := range_eq_top.mp F.range_rangeRestrict
  obtain ⟨K,hk,h⟩ := descend (W := ↥F.range) ha.1 hs F.rangeRestrict hf (fun x y ↦ he x y)
  have hp := positive_of_regular hk (ht.quotient _ hf h)
  refine ⟨hs,?_⟩
  intro x
  have hx := hp.2 (F.rangeRestrict x)
  rw [h] at hx
  change 0 ≤ (⟪F (T x),F x⟫_ℂ).re at hx
  rw [he] at hx
  exact hx

theorem triple (ha : A.IsPositive) (hb : B.IsPositive) (hc : C.IsPositive)
    (hs : (A*B*C).IsSymmetric) : (A*B*C).IsPositive := by
  rw [mul_assoc] at hs ⊢
  exact positive_of_gram_regular ha hs (regular_product hb hc)

end Upq.Hermitian
