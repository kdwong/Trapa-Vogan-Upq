import Upq.Aq.BlockAlternation
import Upq.Aq.LeviHighest

/-! # A highest coefficient and a Weyl character on one Levi block -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
open Angular
variable {p q n : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
  {α : Type} (e : α ≃ Fin (p+q)) {r x y : α → ℤ} {k : Fin I.length}
  {X Y : Representations.{0} P.pair}

abbrev blockAt (i : α) := P.layout.block (e i)
abbrev diagonal (U : Representations.{0} P.pair) (i : α) := U.action (P.diagonal (e i))

namespace Block

variable (s : Slots (blockAt P e) k n) {μ : Weight n}

def localOrder : Fin n ≃ P.layout.fiber k :=
  s.trans (e.subtypeEquiv (p := fun i ↦ blockAt P e i = k)
    (q := fun i ↦ P.layout.block i = k) fun _ ↦ Iff.rfl)

theorem single (hs : StrictAnti (fun i ↦ r (s i))) (hμ : Antitone μ) :
    ∃ (X : Representations.{0} P.pair) (F : RingOf α), FiniteDimensional ℂ X.V ∧
      (∀ a b, P.layout.block a ≠ k → units P X (a,b) = 0) ∧
      TopCoefficient P e r (insertWeight s μ) X ∧ IsCharacter (diagonal P e X) F ∧
      ∀ [Fintype α] [DecidableEq α] (t : ℤ), (∀ i : Fin n, x (s i) = t - i.val) →
        F * numerator (labels (blockAt P e)) x =
          numerator (labels (blockAt P e)) (x + insertWeight s μ) := by
  obtain ⟨L,hL,h⟩ := P.factor_exists (localOrder P e s) hμ
  obtain ⟨X,d,hd,ho⟩ := P.factor_apply (localOrder P e s) h
  have hz (a b) (ha : P.layout.block a ≠ k) : units P X (a,b) = 0 := by
    simp only [units,Parabolic.matrixUnit]
    split
    · exact ho _ ha
    exact map_zero _
  have hI (i j : Fin n) (v) :
      d (units P X (e (s i),e (s j)) v) = L.E i j (d v) := by
    have he : P.layout.block (e (s i)) = P.layout.block (e (s j)) :=
      (s i).property.trans (s j).property.symm
    simp only [units,Parabolic.matrixUnit,dif_pos he]
    exact hd i j v
  have hm (i : α) : units P X (e i,e i) = diagonal P e X i := by
    simp only [units,Parabolic.matrixUnit]
    rfl
  have hx (a : α) (ha : blockAt P e a = k) : ∃ i, (s i).val = a :=
    ⟨_,congrArg Subtype.val (s.apply_symm_apply ⟨a,ha⟩)⟩
  obtain ⟨S,hS⟩ := support_finite L
  let T := S.filter fun a ↦ CompactCharacter.degree L a ≠ 0
  have ht (a) : a ∈ T ↔ CompactCharacter.degree L a ≠ 0 :=
    ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr ⟨hS a h,h⟩⟩
  refine ⟨X,weightSum L T (insertWeight s),d.symm.finiteDimensional,hz,?_,?_,
    fun t hu ↦ multiply s hL ht t hu⟩
  · obtain ⟨v,φ,hφ,hlo,hdiag⟩ := compact_coefficient hL
    refine ⟨d.symm v,φ.comp d.toLinearMap,⟨by simp [hφ.value],?_⟩,?_,?_⟩
    · intro A hA w
      have hb (ij : Fin n × Fin n) (u) :
          d.conj A (L.E ij.1 ij.2 u) = L.E ij.1 ij.2 (d.conj A u) := by
        obtain ⟨a,rfl⟩ := d.surjective u
        change d (A (d.symm _)) = L.E ij.1 ij.2 (d (A (d.symm (d a))))
        rw [← hI,d.symm_apply_apply,d.symm_apply_apply,hA,hI]
      apply d.injective
      have hc := hφ.scalar (d.conj A) hb (d w)
      change d (A (d.symm (d w))) = φ (d (A (d.symm v))) • d w at hc
      rw [d.symm_apply_apply] at hc
      rw [map_smul]
      exact hc
    · intro i j hij u
      by_cases hi : blockAt P e i = k
      · obtain ⟨i,rfl⟩ := hx i hi
        by_cases hj : blockAt P e j = k
        · obtain ⟨j,rfl⟩ := hx j hj
          change φ (d _) = _
          rw [hI,hlo i j (hs.lt_iff_gt.mp hij)]
        have hne : P.layout.block (e (s i)) ≠ P.layout.block (e j) :=
          fun h ↦ hj (h.symm.trans (s i).property)
        simp only [units,Parabolic.matrixUnit,dif_neg hne,map_zero,LinearMap.zero_apply]
      rw [hz _ _ hi,LinearMap.zero_apply,map_zero]
    intro i u
    by_cases hi : blockAt P e i = k
    · obtain ⟨i,rfl⟩ := hx i hi
      change φ (d _) = _
      rw [hI,hdiag,insertWeight_apply]
      rfl
    rw [hz _ _ hi,LinearMap.zero_apply,map_zero,insertWeight,dif_neg hi,Int.cast_zero,zero_mul]
  have : FiniteDimensional ℂ X.V := d.symm.finiteDimensional
  refine compact_weights hL.rational (fun a ↦ (ht a).mpr) _ _ d ?_
  intro a v hv i
  apply d.injective
  rw [map_smul,← hm]
  by_cases hi : blockAt P e i = k
  · obtain ⟨i,rfl⟩ := hx i hi
    rw [hI,hv i,insertWeight_apply]
  rw [hz _ _ hi,LinearMap.zero_apply,map_zero,insertWeight,dif_neg hi,Int.cast_zero,zero_smul]

end Block
end Upq.Aq.Pf.WeylTensor
end
