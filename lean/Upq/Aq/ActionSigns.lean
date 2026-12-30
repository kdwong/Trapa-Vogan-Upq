import Upq.Aq.Transpose

/-! # Proposition 24.1 in degree one, including both signs in Section 29 -/

noncomputable section
open ClassicalFPP LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Aq
open Angular
variable {p q : ℕ} {A : Order q} {T : Rows} {C F : Coeff q} {L : Space q}
  {r : ℤ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}


namespace Correspondence

theorem forward (U : Correspondence A C) (hl : L.Rational)
    {z : ℝ} (h : C.Nonnegative U.H (C.P z)) : A.PolyNonnegative L z := by
  intro x hx
  obtain ⟨S,hs⟩ := U.realize _ hl.defining x hx
  rw [← U.trace hl.defining hs (U.poly hl hs z)]
  exact Coeff.trace_nonnegative h _ _ (C.auxiliary_apply L z S)

theorem reverse (U : Correspondence A C) (hl : L.Rational)
    {z : ℝ} (h : C.Nonnegative U.H (fun i j ↦ C.P (1-q-z) j i)) :
    A.reflected.PolyNonnegative L.reflected z := by
  intro x hx
  obtain ⟨y,rfl⟩ : ∃ y, L.reverseAux y = x := ⟨_,L.reverse_back x⟩
  have hy := L.back_weight A hx
  rw [L.back_reverse] at hy
  rw [A.reflected_P,L.reverseAux_H hl A (A.Q_weight hl hy _),L.reverseAux_inner]
  obtain ⟨S,hs⟩ := U.realize _ hl.contragredient y hy
  obtain ⟨R,hr,he⟩ := U.dual hl hs z
  rw [← U.trace hl.contragredient hs hr]
  exact Coeff.trace_nonnegative h S R he

variable (U : Correspondence A ((W G X).adjust r)) (ha : A.Presents T)
  (K : G.Form X) (hk : ∀ x ≠ 0, 0 < (K.toForm x x).re)

include ha hk U in
theorem R_positive {t : ℝ} (ht : t+r/2 = offset p q) :
    ((W G X).adjust r).Nonnegative U.H (((W G X).adjust r).P t) := by
  obtain ⟨H,hH,he⟩ := U.normalized_form ha ⟨K,hk⟩
  apply Coeff.gram (C := (W G X).adjust r) H.toForm hH
    (fun (k : Fin p) j x ↦ G.units X (.inl k) (.inr j) x.val) 1 zero_le_one
  intro i j x y
  rw [he,Complex.ofReal_one,one_mul]
  change (W G X).V at x y
  change H.toForm x.val ((W G X).P (t+r/2) i j y).val = _
  rw [ht,W_at_offset]
  change H.toForm x.val (-CB (G.units X) i j y.val) = _
  simp only [CB,LinearMap.sum_apply,Module.End.mul_apply,map_neg,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [G.units_adjoint X H]
  simp [sign]

include ha hk U in
theorem S_positive {t : ℝ} (ht : 1-q-t+r/2 = offset p q-p) :
    ((W G X).adjust r).Nonnegative U.H (fun i j ↦ ((W G X).adjust r).P (1-q-t) j i) := by
  obtain ⟨H,hH,he⟩ := U.normalized_form ha ⟨K,hk⟩
  apply Coeff.gram (C := (W G X).adjust r) H.toForm hH
    (fun (k : Fin p) j x ↦ G.units X (.inr j) (.inl k) x.val) 1 zero_le_one
  intro i j x y
  rw [he,Complex.ofReal_one,one_mul]
  change (W G X).V at x y
  change H.toForm x.val ((W G X).P (1-q-t+r/2) j i y).val = _
  rw [ht,W_opposite]
  rw [map_neg,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [G.units_adjoint X H]
  simp [sign]

end Correspondence

theorem Represents.signs (h : Represents G X T (origin p q))
    (hu : X.IsUnitarizable G.context.conjugation) :
    Opposition.polynomial T 0 ∧ Opposition.polynomial (dual T) (origin p q) := by
  obtain ⟨K,hk⟩ := hu
  constructor
  · intro n A ha L hl
    have hn := (A.card T ha).symm.trans h.1
    subst n
    obtain ⟨U⟩ := h.2 A ha
    apply U.forward hl
    apply U.R_positive ha K hk
    simp [origin,offset]
  · intro n A ha L hl
    have hb := ha.reflect
    rw [dual_dual] at hb
    have hn := (A.reflected.card T hb).symm.trans h.1
    subst n
    obtain ⟨U⟩ := h.2 A.reflected hb
    obtain ⟨M,hm,rfl⟩ := L.reflect_surj hl
    rw [← A.reflected_twice]
    apply U.reverse hm
    apply U.S_positive hb K hk
    unfold origin offset
    push_cast
    ring

end Upq.Aq
