import Upq.Aq.DeterminantPolynomial

/-! # Trace over the one-dimensional upper determinant -/

noncomputable section
section
open LinearMap Finset Equiv Function
open scoped InnerProductSpace
namespace Upq.Aq.Minor
open Angular Angular.Space
variable {p q d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Compact.Action p q V} {F : Indices d q → V}
  {I : Indices d p} {k l : Fin d}

variable {F : Indices p q → V} {f : Fin q → Indices p q → V}

theorem Alt.perm (hf : Alt F) (σ : Perm (Fin p)) (B : Indices p q) :
    F (B ∘ σ) = parity σ • F B := by
  induction σ using Equiv.Perm.swap_induction_on generalizing B with
  | one => simp [parity_one]
  | swap_mul σ i j hij ih =>
    change F ((B ∘ swap i j) ∘ σ) = _
    rw [ih,hf i j hij,parity_mul,parity_swap hij]
    simp

theorem Alt.vanish (hf : Alt F) {B : Indices p q} (hb : ¬ Injective B) : F B = 0 := by
  unfold Injective at hb
  push Not at hb
  obtain ⟨i,j,e,hij⟩ := hb
  exact hf.repeated hij e

def number (p : ℕ) : ℝ :=
  ∑ I : Indices p p, if Injective I then (1:ℝ) else 0

theorem number_pos (p : ℕ) : 0 < number p := by
  apply sum_pos'
  · intro i _
    split <;> simp
  · exact ⟨_root_.id,mem_univ _,by rw [if_pos injective_id]; exact one_pos⟩

theorem full_trace {Y Z : Indices p p → V} (hy : Alt Y) (hz : Alt Z) (H : Sesqui V) :
    ∑ I, H (Y I) (Z I) = (number p:ℂ) * H (Y _root_.id) (Z _root_.id) := by
  rw [number,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro I _
  split
  next hi =>
    let σ : Perm (Fin p) := Equiv.ofBijective I ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
    change H (Y (_root_.id ∘ σ)) (Z (_root_.id ∘ σ)) = _
    rw [hy.perm,hz.perm]
    rcases parity_cases σ with h|h <;> simp [h]
  next hi => simp [hy.vanish hi]


end Upq.Aq.Minor
end

section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Aq
open Angular Angular.Space
variable {p q d : ℕ} {C : Coeff q} {A : Order q} {L M : Space q} {t : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p q V}

namespace Realization
variable {U : Realization A C E t} {S T : (L.power p).V →ₗ[ℂ] C.V} {x y : (L.power p).V}

theorem determinant_trace (hl : L.Rational)
    (hs : U.represents (L.power p) S x) (ht : U.represents (L.power p) T y)
    (hx : L.Signed (d := p) (-1) x) (hy : L.Signed (d := p) (-1) y) :
    (Minor.number p:ℂ) * tracePair L U.K
      (U.minorMap L _root_.id S) (U.minorMap L _root_.id T) =
    ⟪A.H (L.power p) (A.fused L t (-1) p y),x⟫_ℂ := by
  rw [← U.gram_formula hl hs ht hx hy,pairing_sum,tracePair_apply,mul_sum]
  exact sum_congr rfl fun i _ ↦ (Minor.full_trace
    (Minor.act_alt U.units (U.alternating hl hs hx (stdOrthonormalBasis ℂ L.V i)))
    (Minor.act_alt U.units (U.alternating hl ht hy (stdOrthonormalBasis ℂ L.V i))) U.K).symm

end Realization

section
variable {U : Realization A C E t} {F : Coeff q}
  {S T : (L.source p).V →ₗ[ℂ] C.V} {x y : (L.source p).V}
  {P Q : L.V →ₗ[ℂ] F.V}

/-! ## The invariant space after twisting by the inverse determinant -/

/-- The inclusion j identifies the target space with the upper determinant
space before twisting. The scalar r records the choice of origin. -/
structure DetSpace (U : Realization A C E t) (F : Coeff q) where
  r : ℤ
  j : F.V →ₗ[ℂ] V
  inj : Function.Injective j
  reach : ∀ v, Minor.Character E v → v ∈ LinearMap.range j
  old : ∀ a b v, Minor.D E a b (U.ι v) =
    U.ι (C.D a b v) + (if a = b then (r:ℂ) else 0) • U.ι v
  lower : ∀ a b v, j (F.D a b v) =
    Minor.D E a b (j v) + (if a = b then 1-(r:ℂ) else 0) • j v
  poly : ∀ z : ℝ, ∀ a b v, j (F.P (t+z) a b v) =
    quad (Minor.remove E) (1-z) a b (j v)
  simple : Nontrivial F.V → F.Simple

namespace DetSpace
variable (W : DetSpace U F)

def H : Sesqui F.V := pull U.K W.j

theorem H_apply (v w : F.V) : W.H v w = U.K (W.j v) (W.j w) := rfl

theorem pos : F.Positive W.H := fun _ hv ↦ U.positive _ ((map_ne_zero_iff _ W.inj).mpr hv)

theorem remove_adjoint :
    TensorPair.UnitAdjoint (Minor.remove E) sign U.K := by
  intro i j x y
  by_cases h : i = j
  · subst j
    have he : sign i * sign i = 1 := by cases i <;> simp [sign]
    simp only [Minor.remove,if_true,LinearMap.sub_apply,Module.End.one_apply,map_sub,he,one_smul]
    rw [U.unitAdjoint,he,one_smul]
  · simp only [Minor.remove,if_neg h,if_neg (Ne.symm h),sub_zero]
    exact U.unitAdjoint _ _ _ _

theorem adj : F.Adjoint W.H := by
  constructor
  · intro i j v w
    rw [H_apply,H_apply,W.lower,W.lower,map_add,LinearMap.add_apply,map_add,
      Minor.D,Minor.D,U.unitAdjoint]
    by_cases e : i = j
    · subst j
      simp [sign]
    · simp [e,Ne.symm e,sign]
  · intro z i j v w
    obtain ⟨u,rfl⟩ : ∃ u : ℝ, z = t+u := ⟨z-t,by ring⟩
    rw [H_apply,H_apply,W.poly,W.poly]
    exact quad_adjoint (remove_adjoint (U := U)) _ _ _ _ _

def Covers (L : Space q) (S : (L.source p).V →ₗ[ℂ] C.V) (P : L.V →ₗ[ℂ] F.V) :=
  W.j.comp P = U.minorMap L.minus _root_.id S

theorem cover (hl : L.Rational) (hs : U.represents (L.source p) S x)
    (hx : L.minus.Signed (d := p) (-1) x) : ∃ P, W.Covers L S P := by
  have h : LinearMap.range (U.minorMap L.minus _root_.id S) ≤ LinearMap.range W.j := by
    rintro _ ⟨v,rfl⟩
    exact W.reach _ (Minor.character U.units (U.alternating (hl.twist (-1)) hs hx v)
      (fun _ ↦ U.fixed _))
  let M := (U.minorMap L.minus _root_.id S).codRestrict (LinearMap.range W.j)
    (fun v ↦ h ⟨v,rfl⟩)
  refine ⟨(LinearEquiv.ofInjective W.j W.inj).symm.toLinearMap.comp M,?_⟩
  apply LinearMap.ext
  intro v
  exact LinearEquiv.ofInjective_symm_apply W.j (h := W.inj) (M v)

end DetSpace

theorem elementary_action (L : Space q) (a b : Fin q) (I : Indices d q) (v : L.V) :
    (L.power d).E a b (L.elementary I v) =
    L.elementary I (L.E a b v) + ∑ k,
      if I k = b then L.elementary (Function.update I k a) v else 0 := by
  induction d with
  | zero => simp [Space.power,Space.elementary]
  | succ d ih =>
    obtain ⟨c,J,rfl⟩ := Minor.unhead I
    have he (c : Fin q) (I : Indices d q) (v : L.V) :
        L.elementary (Minor.head c I) v = (L.power d).insertAt c (L.elementary I v) := by
      rw [elementary_next,Minor.head_zero,Minor.head,Fin.tail_cons]
    rw [he,he,Fin.sum_univ_succ,Minor.head_zero,Minor.update_first,he]
    change (L.power d).defining.E _ _ _ = _
    rw [Space.insert_action,ih,map_add,map_sum]
    have h₁ (k : Fin d) : (L.power d).insertAt c
        (if J k = b then L.elementary (Function.update J k a) v else 0) =
        (if Minor.head c J k.succ = b then L.elementary
          (Function.update (Minor.head c J) k.succ a) v else 0) := by
      rw [Minor.head_succ,Minor.update_head,he]
      split <;> simp
    rw [sum_congr rfl fun k _ ↦ h₁ k]
    by_cases e : b = c <;> simp [e,Ne.symm]
    abel

namespace DetSpace
variable {W : DetSpace U F}

/-! ## Compact equivariance of the determinant map -/

theorem Covers.apply (h : W.Covers L S P) (v : L.V) :
    W.j (P v) = Minor.act E _root_.id (U.array L.minus S v) :=
  LinearMap.congr_fun h v

theorem lower_array (W : DetSpace U F) (hs : U.represents (L.source p) S x)
    (a b : Fin q) (B : Indices p q) (v : L.V) :
    Minor.D E a b (U.array L.minus S v B) =
      U.array L.minus S (L.E a b v) B +
      (∑ k, if B k = b then U.array L.minus S v (Function.update B k a) else 0) -
      (if a = b then 1-(W.r:ℂ) else 0) • U.array L.minus S v B := by
  have he : S ∈ (L.minus.power p).intertwiners C.D := U.lower hs
  have hf (i) : U.ι (S (if B i = b then
      L.minus.elementary (Function.update B i a) v else 0)) =
      if B i = b then U.array L.minus S v (Function.update B i a) else 0 := by
    split <;> simp [Realization.array]
  rw [Realization.array,W.old,← he (a,b),elementary_action,map_add,map_sum,map_add,map_sum]
  rw [sum_congr rfl (fun k _ ↦ hf k)]
  have hg : L.minus.E a b v = L.E a b v + (if a = b then (-1:ℂ) else 0) • v := by
    simpa only [Int.cast_neg,Int.cast_one] using L.twist_apply (-1) a b v
  rw [hg,map_add,map_smul,map_add,map_smul,map_add,map_smul]
  unfold Realization.array
  split <;> module

theorem Covers.equivariant (h : W.Covers L S P)
    (hs : U.represents (L.source p) S x) : P ∈ L.intertwiners F.D := by
  rintro ⟨a,b⟩ v
  symm
  apply W.inj
  rw [W.lower,h.apply,h.apply,Minor.lower_act U.units]
  simp only [← map_sum (Minor.act E _root_.id),← map_smul,← map_sub,← map_add]
  congr 1
  funext B
  rw [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,W.lower_array hs]
  abel

theorem Covers.trace (h : W.Covers L S P) (g : W.Covers L T Q)
    (hl : L.Rational) (hs : U.represents (L.source p) S x) (ht : U.represents (L.source p) T y)
    (hx : L.minus.Signed (d := p) (-1) x) (hy : L.minus.Signed (d := p) (-1) y) :
    (Minor.number p:ℂ) * tracePair L W.H P Q = ⟪Order.Shift.form A L t p y,x⟫_ℂ := by
  rw [Order.Shift.form_apply,← U.determinant_trace (hl.twist (-1)) hs ht hx hy,← h,← g,
    tracePair_apply,tracePair_apply]
  rfl

theorem power_adjoint_elementary (L M : Space q) (f : L.V →ₗ[ℂ] M.V)
    (B : Indices p q) (v : L.V) :
    adjoint (powerMap (L := M) (M := L) (adjoint f) p) (L.elementary B v) =
    M.elementary B (f v) := by
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right,elementary_inner,elementary_inner,power_entry,adjoint_inner_left]

theorem Covers.natural (h : W.Covers L S P) (f : M.V →ₗ[ℂ] L.V) :
    W.Covers M (S.comp (adjoint (powerMap (L := L.minus) (M := M.minus) (adjoint f) p)))
      (P.comp f) := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,h.apply,Realization.minor_apply]
  congr 1
  funext B
  rw [Realization.array,Realization.array,LinearMap.comp_apply,power_adjoint_elementary]

section
/-! ## Transport of the polynomial through the determinant map -/

variable {S : (L.defining.source p).V →ₗ[ℂ] C.V} {x : (L.defining.source p).V}
  {P : L.Bundle →ₗ[ℂ] F.V}

theorem rotate_adjoint (L : Space q) (p : ℕ) :
    adjoint (L.rotateExtra p) = L.restoreExtra p := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left,← L.rotate_inner p _ w,L.rotate_restore]

theorem restore_elementary (L : Space q) (B : Indices p q) (a : Fin q) (v : L.V) :
    L.restoreExtra p (L.defining.minus.elementary B (L.insertAt a v)) =
    L.minus.elementary (Minor.head a B) v := by
  apply ext_inner_left ℂ
  intro w
  rw [← rotate_adjoint,adjoint_inner_right,elementary_inner,insert_inner,
    rotateExtra_component,elementary_inner,Minor.head,entry_cons]

theorem rotate_elementary (L : Space q) (B : Indices p q) (a : Fin q) (v : L.V) :
    L.rotateExtra p (L.minus.elementary (Minor.head a B) v) =
      L.defining.minus.elementary B (L.insertAt a v) := by rw [← restore_elementary,rotate_restore]

def nextMap (L : Space q) (S : (L.defining.source p).V →ₗ[ℂ] C.V)
    (t : ℤ) (z : ℝ) : (L.defining.source p).V →ₗ[ℂ] C.V :=
  (C.auxiliary (L.source p) (t+z)
    ((S.comp (L.rotateExtra p)).comp (Order.rMatrix L.minus p z))).comp (L.restoreExtra p)

theorem next_rep (hl : L.Rational) (hs : U.represents (L.defining.source p) S x) (z : ℝ) :
    U.represents (L.defining.source p) (nextMap L S t z) (A.advance L t p z x) := by
  have hm := (hl.twist (-1)).power (p+1)
  have hn := (hl.defining.twist (-1)).power p
  have he : L.rotateExtra p ∈ (L.minus.power (p+1)).intertwiners (L.defining.source p).E :=
    fun ij v ↦ (L.rotate_equiv p ij.1 ij.2 v).symm
  have h₁ := U.natural hn hm _ _ hs _ he
  rw [rotate_adjoint] at h₁
  have h₂ := U.natural hm hm _ _ h₁ _ (rMatrix_equiv _ _ z)
  rw [rMatrix_adjoint] at h₂
  have h₃ := U.poly ((hl.twist (-1)).power p) h₂ (t+z)
  have h₄ := U.toCorrespondence.push hm hn h₃ _ he
  rw [rotate_adjoint] at h₄
  exact h₄

def fields (U : Realization A C E t) (L : Space q)
    (S : (L.defining.source p).V →ₗ[ℂ] C.V) (v : L.V) (b : Fin q) :=
  U.array L.defining.minus S (L.insertAt b v)

theorem next_array (U : Realization A C E t) (L : Space q)
    (S : (L.defining.source p).V →ₗ[ℂ] C.V) (v : L.V) (a : Fin q) (z : ℝ) :
    fields U L (nextMap L S t z) v a =
    Minor.row (quad E (-z)) (((z:ℂ)+p-1) • fields U L S v + Minor.J (fields U L S v)) a := by
  funext B
  rw [fields,Realization.array,nextMap,LinearMap.comp_apply,restore_elementary,elementary_next,
    Minor.head_zero,Minor.head,Fin.tail_cons,Coeff.auxiliary_apply,map_sum,Minor.row]
  apply sum_congr rfl
  intro b _
  have hb : (L.source p).insertAt b (L.minus.elementary B v) =
      L.minus.elementary (Minor.head b B) v := by
    rw [elementary_next,Minor.head_zero,Minor.head,Fin.tail_cons]
  rw [← sub_neg_eq_add,U.coeff,LinearMap.comp_apply,LinearMap.comp_apply,hb,rMatrix_elementary,
    map_add,map_smul,map_sum,rotate_elementary,map_add,map_smul,map_sum,
    map_add,map_smul,map_sum,Pi.add_apply,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,Minor.J]
  congr 2
  exact sum_congr rfl fun k _ ↦ by rw [rotate_elementary]; rfl

theorem Covers.next (h : W.Covers L.defining S P)
    (hl : L.Rational) (hs : U.represents (L.defining.source p) S x)
    (hx : L.defining.minus.Signed (d := p) (-1) x) (z : ℝ) :
    W.Covers L.defining (nextMap L S t z) (((z:ℂ)+p) • F.auxiliary L (t+z) P) := by
  apply L.column_ext
  intro a v
  have hf (b) : Minor.Alt (fields U L S v b) :=
    U.alternating (hl.defining.twist (-1)) hs hx (L.insertAt b v)
  have hw (b) : Minor.Fixed E (fields U L S v b) := fun _ ↦ U.fixed _
  rw [LinearMap.comp_apply,LinearMap.smul_apply,Coeff.auxiliary_apply,map_smul,map_sum]
  change _ = Minor.act E _root_.id (fields U L (nextMap L S t z) v a)
  rw [next_array,← Minor.determinant_poly U.units hf hw]
  congr 1
  exact sum_congr rfl fun b _ ↦ by rw [W.poly,h.apply]; rfl
end

end DetSpace
end

end Upq.Aq
end

end
