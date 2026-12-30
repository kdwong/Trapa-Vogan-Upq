import Upq.Aq.ActionMinor

/-! # The unnormalized trace over one upper index -/

noncomputable section
open LinearMap Finset Equiv Function
open scoped InnerProductSpace

namespace Upq.Aq.Minor
open Angular Angular.Space
variable {p q d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Compact.Action p q V} {F : Indices d q → V}
  {I : Indices d p} {k l : Fin d}

variable (h : TensorPair.MatrixUnits E)
include h

theorem opposite_sum {v : V} (hv : FixedUpper E v) (a b : Fin q) :
    ∑ i, R E i b (S E a i v) = CB E a b v - (p:ℂ) • D E a b v := by
  simp only [CB,LinearMap.sum_apply,Module.End.mul_apply]
  change _ = ∑ i, S E a i (R E i b v) - _
  simp only [SR h,if_true,show ∀ i, A E i i v = 0 from fun i ↦ hv _ _,ite_self,sub_zero,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul,add_sub_cancel_right]

variable {F : Indices (d+1) q → V}

theorem opposite_act (hw : Fixed E F) (I : Indices d p) (a : Fin q) :
    ∑ i : Fin p, act E (head i I) (fun B ↦ S E a i (F B)) =
      act E I (fun B ↦ ∑ b, (CB E a b (F (head b B)) - (p:ℂ) • D E a b (F (head b B)))) := by
  simp only [act_head,act_comm h]
  simp only [← map_sum (act E I)]
  congr 1
  funext B
  simp only [Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ opposite_sum h (hw _) a b

def endTerm (E : Compact.Action p q V) (s : ℂ) (I : Indices d p) (a : Fin q)
    (F : Indices (d+1) q → V) :=
  (∑ b, act E I (fun B ↦ D E a b (F (head b B)))) + s • act E I (fun B ↦ F (head a B))

theorem total_edge (hf : Alt F) (I : Indices d p) (a : Fin q) (s : ℂ) :
    (∑ i : Fin p, ∑ k : Fin (d+1), if head i I k = i then edge E s (head i I) k a F else 0) =
      ((p:ℂ)-d) • endTerm E s I a F := by
  simp only [Fin.sum_univ_succ,head_zero,head_succ,if_true,sum_add_distrib]
  have he (i : Fin p) : edge E s (head i I) 0 a F = endTerm E s I a F := edge_first _ _ _ _ _ _
  simp only [he,sum_const,card_univ,Fintype.card_fin]
  rw [sum_comm]
  have hu (k : Fin d) : (∑ i, if I k = i then edge E s (head i I) k.succ a F else 0) =
      -endTerm E s I a F := by
    rw [sum_ite_eq,if_pos (mem_univ _),edge_exchange h hf,update_eq_self,he]
  rw [sub_smul]
  simp only [hu,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul,
    smul_neg,sub_eq_add_neg]

theorem one_upper (hf : Alt F) (hw : Fixed E F) (I : Indices d p) (a : Fin q) :
    -(∑ i, S E a i (act E (head i I) F)) =
      act E I (fun B ↦ ∑ b, quad E d a b (F (head b B))) := by
  simp only [lower_product h hf hw,Nat.cast_succ,add_sub_cancel_right,sum_add_distrib]
  rw [opposite_act h hw,total_edge h hf,endTerm,← map_sum (act E I),
    ← map_smul,← map_add,← map_smul,← map_add,← map_neg]
  congr 1
  funext B
  have he (x : Fin q) (v : V) : quad E d a x v =
      (if a = x then ((d:ℂ)*(d-p)) • v else 0) + (d:ℂ) • D E a x v - CB E a x v := by
    by_cases hx : a = x <;> simp [quad,hx,Axes.D,D]
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Finset.sum_apply,he,
    sum_sub_distrib,sum_add_distrib,← smul_sum,sum_ite_eq,mem_univ,if_true]
  change _ = ((d:ℂ)*(d-p)) • F (head a B) + (d:ℂ) • (∑ b, D E a b (F (head b B))) - _
  module

end Upq.Aq.Minor

/-! ## The exterior Gram recurrence, without division by a dimension -/

namespace Upq.Aq.Minor
open Angular Angular.Space
variable {p q d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Compact.Action p q V} {F : Indices d q → V}
  {I : Indices d p} {k l : Fin d}

def gram (E : Compact.Action p q V) (H : Sesqui V) (F G : Indices d q → V) :=
  ∑ I, H (act E I F) (act E I G)

variable {H : Sesqui V} (h : TensorPair.MatrixUnits E)
    (hk : TensorPair.UnitAdjoint E sign H)
include h

theorem gram_zero (hf : Alt F) (hd : p < d) (H : Sesqui V) (G : Indices d q → V) :
    gram E H F G = 0 := by
  have h₀ (I) : act E I F = 0 := (act_alt h hf).zero hd I
  simp [gram,h₀]

include hk

theorem gram_step {G : Indices (d+1) q → V} (hg : Alt G) (hw : Fixed E G)
    (F : Indices (d+1) q → V) :
    gram E H F G = ∑ a, gram E H (fun B ↦ F (head a B))
      (fun B ↦ ∑ b, quad E d a b (G (head b B))) := by
  unfold gram
  rw [sum_heads,sum_comm,sum_comm (s := (univ : Finset (Fin q)))]
  apply sum_congr rfl
  intro I _
  have he (i : Fin p) : H (act E (head i I) F) (act E (head i I) G) =
      ∑ a, H (act E I (fun B ↦ F (head a B))) (-S E a i (act E (head i I) G)) := by
    rw [act_head E _ _ F,map_sum,LinearMap.sum_apply]
    exact sum_congr rfl fun a _ ↦ by rw [R,hk]; simp [sign,S]
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← map_sum,sum_neg_distrib,one_upper h hg hw]


end Upq.Aq.Minor

namespace Upq.Aq
open Angular Angular.Space
variable {p q d : ℕ} {C : Coeff q} {A : Order q} {L : Space q} {t : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p q V}

/-- A compact multiplicity description with the given raising operators.
The form includes the scalar in the opposition pairing. -/
structure Realization (A : Order q) (C : Coeff q) (E : Compact.Action p q V)
    (t : ℤ) extends Correspondence A C where
  K : Sesqui V
  positive : ∀ x ≠ 0, 0 < (K x x).re
  units : TensorPair.MatrixUnits E
  unitAdjoint : TensorPair.UnitAdjoint E sign K
  ι : C.V →ₗ[ℂ] V
  inj : Function.Injective ι
  metric : ∀ x y, H x y = K (ι x) (ι y)
  fixed : ∀ x, FixedUpper E (ι x)
  coeff : ∀ z : ℝ, ∀ i j x, ι (C.P (t-z) i j x) = quad E z i j (ι x)

namespace Correspondence
variable {U : Correspondence A C} {S T : L.V →ₗ[ℂ] C.V} {x y : L.V}

theorem coincide (hp : C.Positive U.H) (hl : L.Rational)
    (hs : U.represents L S x) (ht : U.represents L T x) : S = T := by
  by_contra h
  have he := hp.trace (L := L) (sub_ne_zero.mpr h)
  have hz : tracePair L U.H (S-T) (S-T) = 0 := by
    simp only [map_sub,LinearMap.sub_apply,U.trace hl hs hs,U.trace hl hs ht,
      U.trace hl ht hs,U.trace hl ht ht,sub_self]
  rw [hz,Complex.zero_re] at he
  exact lt_irrefl _ he

theorem push {M : Space q} (hl : L.Rational) (hm : M.Rational)
    (hs : U.represents L S x) (f : L.V →ₗ[ℂ] M.V) (hf : f ∈ L.intertwiners M.E) :
    U.represents M (S.comp (adjoint f)) (f x) := by
  simpa only [adjoint_adjoint] using
    U.natural hl hm _ _ hs (adjoint f) (adjoint_compact hm hl hf)

end Correspondence
end Upq.Aq

end
