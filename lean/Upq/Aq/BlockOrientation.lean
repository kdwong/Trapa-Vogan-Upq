import Upq.Aq.LanglandsData

/-! # Reconstruction of one block from the positive and tempered parameters -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q : ℕ} {D E : Blocks} {b c : UnitaryBlock}

/-- The choice of a lowest type may reverse the orientation of a
parallelogram exactly when every exponent in it is strictly positive. -/
def SameParameter (b c : UnitaryBlock) : Prop :=
  b = c ∨ b.IsParallelogram ∧ (∀ i, 0 < b.exponent i) ∧ b.reversed = c

def Parity (N : ℕ) (b : UnitaryBlock) : Prop :=
  (b.twiceContent + (N:ℤ) + (if b.shape = .rectangle then 0 else 1)) % 2 = 0

theorem exponents (hb : b.IsValid) :
    (List.ofFn b.exponent : Multiset ℝ) =
      (expanding b).map Prod.snd +
        Multiset.replicate (min b.topSize b.bottomSize - (expanding b).card) 0 := by
  let P := fun i ↦ 0 < b.exponent i
  let S := univ.filter P
  let T := univ.filter fun i ↦ ¬ P i
  have h : S.val + T.val = univ.val := by
    simp only [S,T,filter_val,Multiset.filter_add_not]
  have ht : T.val.map b.exponent = Multiset.replicate T.card 0 := by
    calc
      _ = T.val.map (fun _ ↦ (0:ℝ)) := Multiset.map_congr rfl fun i hi ↦
        le_antisymm (not_lt.mp (mem_filter.mp (show i ∈ T from hi)).2) (hb.2.2.2 i)
      _ = _ := Multiset.map_const' _ _
  have hk : min b.topSize b.bottomSize - (expanding b).card = T.card := by
    have he := congrArg Multiset.card h
    rw [Multiset.card_add,Finset.card_val,Finset.card_val,Finset.card_val,card_univ,Fintype.card_fin] at he
    rw [expanding,Multiset.card_map,Finset.card_val]
    change min _ _ - S.card = _
    omega
  rw [← Fin.univ_val_map,← h,Multiset.map_add,ht,hk,expanding,Multiset.map_map]
  rfl

theorem vanishes_iff :
    temperedPart b = 0 ↔ b.topSize = b.bottomSize ∧ ∀ i, 0 < b.exponent i := by
  let S := univ.filter fun i ↦ 0 < b.exponent i
  have hu : (expanding b).card = S.card := Multiset.card_map _ _
  have hs := remainder_sizes b
  rw [temperedPart]
  constructor
  · intro h
    split at h
    · simp at h
    refine ⟨by omega,?_⟩
    have hall : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin]; omega)
    exact fun i ↦ (mem_filter.mp (show i ∈ S from hall.symm ▸ mem_univ i)).2
  rintro ⟨h,hp⟩
  have he : S = univ := filter_eq_self.mpr fun i _ ↦ hp i
  rw [he,card_univ,Fintype.card_fin] at hu
  exact if_neg (by omega)

theorem SameParameter.data (h : SameParameter b c) (hb : b.IsValid) :
    expanding b = expanding c ∧ temperedPart b = temperedPart c := by
  rcases h with rfl|⟨ht,hp,rfl⟩
  · exact ⟨rfl,rfl⟩
  have he : b.topSize = b.bottomSize := by
    have hv := hb.2.1
    rcases ht with h|h <;> simpa only [h] using hv
  exact ⟨rfl,(vanishes_iff.mpr ⟨he,hp⟩).trans ((vanishes_iff (b := b.reversed)).mpr ⟨he,hp⟩).symm⟩

theorem same_sizes (hp : expanding b = expanding c) (ht : temperedPart b = temperedPart c) :
    b.topSize = c.topSize ∧ b.bottomSize = c.bottomSize := by
  have h : (remainder b).topSize = (remainder c).topSize ∧
      (remainder b).bottomSize = (remainder c).bottomSize := by
    unfold temperedPart at ht
    split_ifs at ht with h₁ h₂
    · rw [Multiset.singleton_inj] at ht
      rw [ht]
      exact ⟨rfl,rfl⟩
    · simp at ht
    · simp at ht
    omega
  have a := remainder_sizes b
  have d := remainder_sizes c
  rw [hp] at a
  omega

private theorem same_shape {N : ℕ} (hb : b.IsValid) (hc : c.IsValid) (h₁ : Parity N b)
    (h₂ : Parity N c) (h : b.twiceContent = c.twiceContent)
    (ht : temperedPart b = temperedPart c) :
    b.shape = c.shape ∨ b.IsParallelogram ∧ (∀ i, 0 < b.exponent i) ∧
      b.reversed.shape = c.shape := by
  by_cases he : temperedPart b = 0
  · obtain ⟨hsize,hp⟩ := vanishes_iff.mp he
    have hsize' := (vanishes_iff.mp (ht.symm.trans he)).1
    have a := hb.2.1
    have d := hc.2.1
    simp only [Parity] at h₁ h₂
    cases u : b.shape <;> cases v : c.shape <;>
      simp [UnitaryBlock.IsParallelogram,UnitaryBlock.reversed,u,v,hp] at a d h₁ h₂ ⊢ <;> omega
  left
  unfold temperedPart at ht he
  split_ifs at ht with h₁ h₂
  · rw [Multiset.singleton_inj] at ht
    have eq := congrArg UnitaryBlock.shape ht
    exact eq
  · simp at ht
  · simp at ht
  exact (he (if_neg h₁)).elim

theorem same_of_data {N : ℕ} (hb : b.IsValid) (hc : c.IsValid) (h₁ : Parity N b)
    (h₂ : Parity N c) (h : b.twiceContent = c.twiceContent)
    (hp : expanding b = expanding c) (ht : temperedPart b = temperedPart c) :
    SameParameter b c := by
  have ho := same_shape hb hc h₁ h₂ h ht
  obtain ⟨u,v⟩ := same_sizes hp ht
  have he : (List.ofFn b.exponent).Perm (List.ofFn c.exponent) :=
    Multiset.coe_eq_coe.mp (by rw [exponents hb,exponents hc,hp,u,v])
  have hx := List.Perm.eq_of_pairwise' (r := (· ≥ ·))
    (List.pairwise_ofFn.mpr fun _ _ e ↦ hb.2.2.1 e.le)
    (List.pairwise_ofFn.mpr fun _ _ e ↦ hc.2.2.1 e.le) he
  obtain ⟨r,s,k,y,a⟩ := b
  obtain ⟨r',s',k',y',a'⟩ := c
  dsimp only at u v h hx
  subst r' s' k'
  have ha : a = a' := List.ofFn_injective hx
  subst a'
  rcases ho with hy|⟨ht,hz,hy⟩
  · change y = y' at hy
    exact .inl (by rw [hy])
  exact .inr ⟨ht,hz,by rw [← show _ = y' from hy]; rfl⟩

end Upq.Aq.Blocks

end
