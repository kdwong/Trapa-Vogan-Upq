import Upq.Aq.UpperAlternating

/-! # Action of the two compact blocks on products of raising operators -/

noncomputable section
open LinearMap Finset Equiv Function
open scoped InnerProductSpace
namespace Upq.Aq.Minor
open Angular Angular.Space
variable {p q d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Compact.Action p q V} {F : Indices d q → V}
  {I : Indices d p} {k l : Fin d}

section
variable (h : TensorPair.MatrixUnits E)
include h

theorem AR (i j m : Fin p) (a : Fin q) (v : V) :
    A E i j (R E m a v) = R E m a (A E i j v) +
      if m = j then R E i a v else 0 := by
  unfold A R
  rw [commutator_eq (unit_bracket h _ _ _ _)]
  by_cases e : m = j <;> simp [e,Ne.symm]

theorem DR (a c b : Fin q) (i : Fin p) (v : V) :
    D E a c (R E i b v) = R E i b (D E a c v) -
      if b = a then R E i c v else 0 := by
  unfold D R
  rw [commutator_eq (unit_bracket h _ _ _ _)]
  by_cases e : b = a <;> simp [e,Ne.symm,sub_eq_add_neg]

theorem SR (a b : Fin q) (j i : Fin p) (v : V) :
    S E a j (R E i b v) = R E i b (S E a j v) +
      (if i = j then D E a b v else 0) - (if a = b then A E i j v else 0) := by
  unfold S A D R
  rw [commutator_eq (unit_bracket h _ _ _ _)]
  by_cases e : i = j <;> by_cases f : a = b <;> simp [e,f,Ne.symm] <;> abel

theorem upper_act (hw : Fixed E F) (i j : Fin p) (I : Indices d p) :
    A E i j (act E I F) = ∑ k, if I k = j then act E (update I k i) F else 0 := by
  induction d with
  | zero => simpa [act,A] using hw Fin.elim0 i j
  | succ d ih =>
    obtain ⟨m,J,rfl⟩ := unhead I
    rw [act_head,map_sum,Fin.sum_univ_succ]
    simp only [AR h,fun b ↦ ih (hw.tail b),head_zero,head_succ,update_head,
      update_first,map_sum,sum_add_distrib,sum_ite_irrel,sum_const_zero]
    rw [sum_comm,add_comm]
    congr 1
    · rw [← act_head]
    · apply sum_congr rfl
      intro k _
      rw [act_head]
      by_cases ek : J k = j <;> simp [ek]

theorem lower_act (a c : Fin q) (I : Indices d p) (F : Indices d q → V) :
    D E a c (act E I F) = act E I (fun B ↦ D E a c (F B)) -
      ∑ k, act E I (fun B ↦ if B k = c then F (update B k a) else 0) := by
  induction d with
  | zero => simp [act]
  | succ d ih =>
    obtain ⟨i,J,rfl⟩ := unhead I
    rw [act_head,map_sum,Fin.sum_univ_succ]
    simp only [DR h,ih,head_zero,head_succ,update_head,update_first,map_sub,map_sum,
      sum_sub_distrib,sum_ite_eq',mem_univ,if_true,act_head]
    have he : ∑ x, R E i x (act E J (fun B ↦ if x = c then F (head a B) else 0)) =
        R E i c (act E J (fun B ↦ F (head a B))) := by
      rw [sum_eq_single c]
      · simp
      · intro b _ hb
        simp [hb,show (fun _ : Indices d q ↦ (0:V)) = 0 from rfl]
      · simp
    rw [he]
    rw [sum_comm (s := (univ : Finset (Fin d)))]
    abel
end

section
/-! ## The two corrections resulting from a compact commutator -/

def slice (E : Compact.Action p q V) (I : Indices d p) (k : Fin d)
    (a : Fin q) (F : Indices d q → V) : V :=
  omitAt E I k (fun B ↦ if B k = a then F B else 0)

def edge (E : Compact.Action p q V) (s : ℂ) (I : Indices d p) (k : Fin d)
    (a : Fin q) (F : Indices d q → V) : V :=
  omitAt E I k (fun B ↦ D E a (B k) (F B)) + s • slice E I k a F

theorem edge_update (E : Compact.Action p q V) (s : ℂ) (I : Indices d p) (k : Fin d)
    (i : Fin p) (a : Fin q) (F : Indices d q → V) :
    edge E s (update I k i) k a F = edge E s I k a F := by
  rw [edge,edge,slice,slice,omit_update]

variable {F : Indices (d+1) q → V}

theorem edge_first (E : Compact.Action p q V) (s : ℂ) (I : Indices d p)
    (i : Fin p) (a : Fin q) (F : Indices (d+1) q → V) :
    edge E s (head i I) 0 a F = ∑ b, act E I (fun B ↦ D E a b (F (head b B))) +
      s • act E I (fun B ↦ F (head a B)) := by
  simp only [edge,slice,omit_zero,head_zero]
  rw [← map_sum (act E I),← map_sum (act E I)]
  congr 3
  funext B
  rw [Finset.sum_apply]
  exact (sum_ite_eq' univ a (fun c ↦ F (head c B))).trans (if_pos (mem_univ _))

theorem edge_later (E : Compact.Action p q V) (s : ℂ) (I : Indices d p) (k : Fin d)
    (i : Fin p) (a : Fin q) (F : Indices (d+1) q → V) :
    edge E s (head i I) k.succ a F =
    ∑ b, R E i b (edge E s I k a (fun B ↦ F (head b B))) := by
  simp only [edge,slice,omit_succ,head_succ,map_add,map_smul,sum_add_distrib,smul_sum]

variable (h : TensorPair.MatrixUnits E)
include h

theorem slice_swap (hf : Alt F) (i : Fin p) (a : Fin q) (I : Indices d p) (k : Fin d) :
    ∑ b, R E i b (slice E I k a (fun B ↦ F (head b B))) =
      - act E (update I k i) (fun B ↦ F (head a B)) := by
  simp only [slice,omit_insert h,update_self,sum_ite_eq',mem_univ,if_true]
  rw [← map_sum,← map_neg]
  congr 1
  funext B
  simp only [Finset.sum_apply,sum_ite_eq,mem_univ,if_true,Pi.neg_apply,hf.head_swap]

theorem edge_next (hf : Alt F) (i : Fin p) (a : Fin q) (I : Indices d p) (k : Fin d) (s : ℂ) :
    edge E (s+1) (head i I) k.succ a F =
      (∑ b, R E i b (edge E s I k a (fun B ↦ F (head b B)))) -
      act E (update I k i) (fun B ↦ F (head a B)) := by
  rw [edge_later,sub_eq_add_neg,← slice_swap h hf,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [← map_add,edge,edge,add_smul,one_smul,add_assoc]

theorem lower_first (hf : Alt F) (i : Fin p) (a : Fin q) (I : Indices d p) :
    ∑ b, D E a b (act E I (fun B ↦ F (head b B))) =
      edge E d (head i I) 0 a F := by
  rw [edge_first]
  simp only [lower_act h,sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset (Fin q))) (t := (univ : Finset (Fin d)))]
  have he (k : Fin d) : ∑ b, act E I (fun B ↦ if B k = b then F (head b (update B k a)) else 0) =
      -act E I (fun B ↦ F (head a B)) := by
    rw [← map_sum,← map_neg]
    congr 1
    funext B
    simp only [Finset.sum_apply,sum_ite_eq,mem_univ,if_true,hf.head_swap,Pi.neg_apply]
  simp only [he,sum_const,card_univ,Fintype.card_fin,smul_neg,sub_neg_eq_add,Nat.cast_smul_eq_nsmul]
end

section
/-! ## Straightening a lowering operator against an alternating product -/

variable (h : TensorPair.MatrixUnits E)
include h

theorem lower_product (hf : Alt F) (hw : Fixed E F) (a : Fin q) (j : Fin p)
    (I : Indices d p) :
    S E a j (act E I F) = act E I (fun B ↦ S E a j (F B)) +
      ∑ k, if I k = j then edge E (d-1) I k a F else 0 := by
  induction d with
  | zero => simp [act]
  | succ d ih =>
    obtain ⟨i,J,rfl⟩ := unhead I
    rw [act_head,map_sum,act_head,Fin.sum_univ_succ,Nat.cast_succ,add_sub_cancel_right]
    simp only [SR h,head_zero,head_succ,sum_sub_distrib,sum_add_distrib,
      sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,if_true,lower_first h hf i]
    rw [upper_act h (hw.tail a)]
    simp only [fun b ↦ ih (hf.tail b) (hw.tail b),map_add,map_sum,sum_add_distrib]
    rw [sum_comm (s := (univ : Finset (Fin q))) (t := (univ : Finset (Fin d)))]
    have he (k : Fin d) :
        (if J k = j then edge E d (head i J) k.succ a F else 0) =
        (∑ b, R E i b (if J k = j then edge E (d-1) J k a (fun B ↦ F (head b B)) else 0)) -
        (if J k = j then act E (update J k i) (fun B ↦ F (head a B)) else 0) := by
      by_cases e : J k = j
      · simp only [if_pos e]
        simpa only [sub_add_cancel] using edge_next h hf i a J k (d-1)
      · simp [e]
    rw [sum_congr rfl (fun k _ ↦ he k),sum_sub_distrib]
    abel_nf
    exact congrArg _ (congrArg _ (add_comm _ _))

variable {F : Indices (d+1) q → V}

theorem edge_exchange (hf : Alt F) (I : Indices d p) (k : Fin d) (a : Fin q) (s : ℂ)
    (i : Fin p) :
    edge E s (head i I) k.succ a F = -edge E s (head i (update I k i)) 0 a F := by
  rw [edge_later,edge_first,neg_add]
  simp only [edge,map_add,map_smul,sum_add_distrib,← smul_sum,slice_swap h hf,smul_neg]
  congr 1
  simp only [omit_insert h]
  rw [← map_sum,← map_sum,← map_neg]
  congr 1
  funext B
  simp only [Finset.sum_apply,sum_ite_eq,mem_univ,if_true,Pi.neg_apply,update_self]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro c _
  rw [hf.head_swap,map_neg]
end

end Upq.Aq.Minor

end
