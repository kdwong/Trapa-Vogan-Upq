import AlgebraicFPP.CompactTangentObject
import Upq.Aq.Translation

/-! # Projection in degree zero and the upper compact weights -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n h : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}

theorem TensorLaw.central {B : Type 1} [AddCommGroup B] {π : ℕ → Multiset ℤ → B → B}
    {C : (ℤ → ℤ) → B} (H : TensorLaw π L k C) (hf : Inflation f) (E : Multiset ℤ) :
    π 0 E (C f) = if liftIC L k f = E then C f else 0 := by
  obtain ⟨x,hx⟩ := enumerate (α := Fin L.card) L (Fintype.card_fin _).symm
  obtain ⟨V,hV,hπ⟩ := H x hx
  let d := fun _ : Fin L.card ↦ false
  have hu : raiseBy (coords k f x) d = coords k f x := by funext i; simp [raiseBy,d]
  have he : enum (coords k f x) = liftIC L k f :=
    (enum_map (fun y ↦ f y + k) x).symm.trans (congrArg (fun R ↦ liftIC R k f) hx)
  rw [hπ f hf,Fintype.sum_eq_single d]
  · rw [hu,he,hV f hf]
    simp [d]
  exact fun b hb ↦ if_neg fun h ↦ hb <| funext fun i ↦
    Bool.toNat_eq_zero.mp (sum_eq_zero_iff.mp h.1 i (mem_univ _))

theorem tail_lower (L : Multiset ℤ) : L.sum ≤ tail L 0 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons x L ih => rw [tail_cons,Multiset.sum_cons]; omega

theorem tail_exact (L : Multiset ℤ) : tail L 0 = L.sum ↔ ∀ z ∈ L, 0 ≤ z := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons x L ih =>
    simp only [tail_cons,Multiset.sum_cons,Multiset.mem_cons,forall_eq_or_imp,← ih]
    have := tail_lower L
    omega

theorem nonnegative_weights {K : Multiset ℤ → Multiset ℤ → ℂ}
    (H : Triangular K p) (hl : L.card = p) (he : E.card = p)
    (ht : E.sum = L.sum) (hp : ∀ z ∈ L, 0 ≤ z) (hk : K L E ≠ 0) :
    ∀ z ∈ E, 0 ≤ z := by
  have h := (H.support L E hl he hk).1 0
  rw [(tail_exact L).mpr hp,← ht] at h
  exact (tail_exact _).mp (le_antisymm h (tail_lower _))

theorem upper_zero {K : Multiset ℤ → Multiset ℤ → ℂ}
    (H : Triangular K p) (hp : q+w.r = p) (hf : Inflation f)
    (a : Fin q → ℤ)
    (ht : (enum a + residual w f).sum = (tested w q f).sum)
    (hk : K (tested w q f) (enum a + residual w f) ≠ 0) :
    ∀ i, a i = 0 := by
  have h := nonnegative_weights H ((tested_card _ _ _).trans hp)
    (by simp [residual,hp]) ht (tested_pos _ _ hf) hk
  rw [tested_total,Multiset.sum_add,add_eq_right] at ht
  exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (s := univ) (f := a)
    (fun j _ ↦ h _ (Multiset.mem_add.mpr (.inl (mem_enum.mpr ⟨j,rfl⟩))))).mp ht i
      (mem_univ i)

/-! ## Compact multiplicities in the free abelian group on simple classes -/

/-- Choose a dominant rearrangement, using zero for multisets of the wrong length. -/
def domRow (n : ℕ) (L : Multiset ℤ) : Fin n → ℤ :=
  if h : ∃ v : Fin n → ℤ, Antitone v ∧ enum v = L then h.choose else 0

theorem domRow.anti (n : ℕ) (L : Multiset ℤ) : Antitone (domRow n L) := by
  unfold domRow
  split
  · rename_i h
    exact h.choose_spec.1
  exact antitone_const

theorem domRow.rearrange (hl : L.card = n) : enum (domRow n L) = L := by
  obtain ⟨v,hv,he⟩ := sorted_enum L hl
  have h : ∃ u : Fin n → ℤ, Antitone u ∧ enum u = L :=
    ⟨v ∘ Fin.revPerm,fun _ _ hij ↦ hv (Fin.rev_le_rev.mpr hij),
      (enum_comp _ v).trans he⟩
  rw [domRow,dif_pos h]
  exact h.choose_spec.2

theorem domRow.exact {v : Fin n → ℤ} (hv : Antitone v) : domRow n (enum v) = v := by
  have he := domRow.rearrange (L := enum v) (n := n) (by simp)
  rw [enum_ofFn,enum_ofFn] at he
  rw [enum_ofFn]
  apply List.ofFn_injective
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) _ _ _ (Multiset.coe_eq_coe.mp he)
  · exact fun _ _ _ _ h h' ↦ le_antisymm h' h
  · exact List.pairwise_ofFn.mpr fun _ _ h ↦ domRow.anti _ _ h.le
  · exact List.pairwise_ofFn.mpr fun _ _ h ↦ hv h.le

def compactType (p q : ℕ) (L E : Multiset ℤ) : Dominant p q :=
  ⟨⟨fun i ↦ (domRow p L i : ℝ),fun j ↦ (domRow q E j : ℝ)⟩,
    fun _ _ h ↦ Int.cast_le.mpr (domRow.anti _ _ h),
    fun _ _ h ↦ Int.cast_le.mpr (domRow.anti _ _ h),
    fun _ ↦ ⟨_,rfl⟩,fun _ ↦ ⟨_,rfl⟩⟩

theorem compactType.lower {γ : Angular.Weight q} (ha : Antitone γ) (p : ℕ) :
    compactType p q (Multiset.replicate p 0) (enum γ) = dominantLower p ha := by
  have hz : enum (fun _ : Fin p ↦ (0:ℤ)) = Multiset.replicate p 0 := by
    rw [enum,Multiset.map_const',card_val,card_univ,Fintype.card_fin]
  apply Subtype.ext
  simp [compactType,dominantLower,lowerType,← hz,domRow.exact (v := fun _ : Fin p ↦ 0)
    antitone_const,domRow.exact ha]
  rfl

def simpleMult (G : UnitaryPair p q) (μ : Dominant p q) : Class G → ℕ :=
  Quot.lift (fun X : SimpleObject G ↦ G.multiplicity X.val μ) (by
    rintro X Y ⟨e⟩
    let τ := G.rep μ
    exact ((τ.tangentHom G.pair X.val).symm.trans
      ((Linear.homCongr ℂ (Iso.refl _) (G.pair.compactRestrictionFunctor.mapIso e)).trans
        (τ.tangentHom G.pair Y.val))).finrank_eq)

def mult (G : UnitaryPair p q) (L E : Multiset ℤ) : Virtual G →ₗ[ℤ] ℤ :=
  Finsupp.lift ℤ ℤ _ (fun a ↦ (simpleMult G (compactType p q L E) a:ℤ))

theorem mult_mono (G : UnitaryPair p q) (L E : Multiset ℤ) : Monotone (mult G L E) := by
  intro u v hu
  rw [← sub_nonneg,← map_sub,mult,Finsupp.lift_apply]
  apply Finsupp.sum_nonneg
  intro i _
  rw [smul_eq_mul]
  exact mul_nonneg (show 0 ≤ (v-u) i from sub_nonneg.mpr (hu i)) (Int.natCast_nonneg _)

theorem mult_single (G : UnitaryPair p q) (X : SimpleObject G) (L E : Multiset ℤ) :
    mult G L E (singletonClass G X) = (G.multiplicity X.val (compactType p q L E):ℤ) := by
  rw [mult,singletonClass,Finsupp.lift_apply,Finsupp.sum_single_index (by simp),one_smul]
  rfl

theorem mult_nonzero {μ : Dominant p q} (hc : X.IsHarishChandra) (ho : G.Occurs X μ) :
    0 < G.multiplicity X μ :=
  (G.occurs_iff_positive X hc μ).mp ho

end Upq.Aq.Pf

end
