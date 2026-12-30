import Upq.Aq.FinalBlock

/-! # Pairing the two factors for each ordered pair of lower variables -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n h : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}
variable (P : Laurent q) (Y : Torus q) (u : Fin q → ℤ) (d : Fin h → ℤ)
  (B : Fin q → Fin q → Prop)
variable {v : Table q} {π : Perm (Fin q)} {K : Multiset ℤ → Multiset ℤ → ℂ}

theorem prod_off_diag (a : Fin q → Fin q → ℂ) :
    (∏ i, ∏ j ∈ univ.erase i, a i j) = ∏ i, ∏ j > i, a i j * a j i := by
  have he (i : Fin q) : (∏ j ∈ univ.erase i, a i j) =
      (∏ j > i, a i j) * (∏ j < i, a i j) := by
    rw [show univ.erase i = Ioi i ∪ Iio i by ext j; simp; omega]
    exact prod_union (disjoint_left.mpr fun _ hj hk ↦ lt_asymm (mem_Ioi.mp hj) (mem_Iio.mp hk))
  simp only [he,prod_mul_distrib]
  congr 1
  have h₁ (i : Fin q) : Iio i = univ.filter (· < i) := by ext j; simp
  have h₂ (i : Fin q) : Ioi i = univ.filter (i < ·) := by ext j; simp
  simp only [h₁,h₂,prod_filter]
  rw [prod_comm]

def kostant (Y : Torus q) : ℂ := ∏ i, ∏ j > i, -Y.y i / (1 - Y.y i / Y.y j)

theorem dist_div (i j : Fin q) (h : i ≠ j) : 1 - Y.y i / Y.y j ≠ 0 :=
  sub_ne_zero.mpr fun he ↦ h (Y.distinct ((div_eq_one_iff_eq (Y.nz _)).mp he.symm))

theorem vand_ratio :
    (∏ i, ∏ j > i, (Y.y j - Y.y i)) * (∏ i, (divisor Y.y i)⁻¹) = kostant Y := by
  have he : (∏ i, divisor Y.y i) =
      ∏ i, ∏ j > i, (1 - Y.y i / Y.y j) * (1 - Y.y j / Y.y i) :=
    prod_off_diag (fun i j ↦ 1 - Y.y i / Y.y j)
  rw [prod_inv_distrib,he,← prod_inv_distrib,← prod_mul_distrib,kostant]
  apply prod_congr rfl
  intro i _
  rw [← prod_inv_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have h : i < j := mem_Ioi.mp hj
  have h₁ := Y.nz i
  have h₂ := Y.nz j
  have h₃ : Y.y i - Y.y j ≠ 0 := sub_ne_zero.mpr (Y.distinct.ne h.ne)
  have h₄ : Y.y j - Y.y i ≠ 0 := sub_ne_zero.mpr (Y.distinct.ne h.ne')
  field_simp
  ring

theorem vand_cancel (h : ℕ) : (Laurent.vand Y h).det * (∏ i, (divisor Y.y i)⁻¹) =
    (∏ i, Y.y i ^ ((h:ℤ)+1)) * kostant Y := by
  rw [Laurent.vand_det,mul_assoc,vand_ratio]

theorem determinant_sum (M : Matrix (Fin q) (Fin q) ℂ) :
    M.det = ∑ π : Perm (Fin q), ε π * ∏ i, M i (π i) := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  rfl

theorem residue_product (π : Perm (Fin q)) :
    (∏ i, Laurent.residue Y (u i) (B i) (π i)) =
      if ∀ i, ¬B i (π i) then
        (∏ j, (divisor Y.y j)⁻¹) * (∏ j, Y.y j ^ (-u (π.symm j))) else 0 := by
  split
  · rename_i hπ
    rw [← prod_mul_distrib]
    apply Fintype.prod_equiv π
    intro i
    rw [Laurent.residue,if_neg (hπ _),symm_apply_apply]
  rename_i he
  push Not at he
  obtain ⟨i,hi⟩ := he
  exact prod_eq_zero (mem_univ i) (by rw [Laurent.residue,if_pos hi])

/-! ## The lower weight of each term in the remaining alternant -/

def distance (w : Column) (f : ℤ → ℤ) (x : ℤ) := w.high+1-f x

def firstRow (w : Column) (f : ℤ → ℤ) (s : Table q) (i : Fin q) :=
  distance w f (upperAt s i).2
def lastRow (w : Column) (f : ℤ → ℤ) (s : Table q) (i : Fin q) :=
  distance w f (lowerAt s i).2

def cuts (s : Table q) (i j : Fin q) := down s j < up s i

def torusPower (Y : Torus q) (a : Fin q → ℤ) := ∏ j, Y.y j ^ (a j)

def exponents (s : Table q) (r : ℤ) (f : ℤ → ℤ) (π : Perm (Fin q)) (j : Fin q) :=
  f (upperAt s (π.symm j)).2 + f (lowerAt s j).2 + r

theorem exponents_eq (s : Table q) (r : ℤ) (f : ℤ → ℤ) (π : Perm (Fin q)) :
    enum (exponents s r f π) = sums r f (labels (s ∘ assign π)) := by
  rw [sums,labels,enum_map,← enum_comp π (exponents s r f π)]
  apply congrArg enum
  funext i
  rw [Function.comp_apply,exponents,symm_apply_apply]
  change _ = angle r f (pair (upperAt s i).2 (lowerAt s (π i)).2)
  rcases le_total (upperAt s i).2 (lowerAt s (π i)).2 with h|h <;> simp [angle,pair,h,add_comm]

theorem covers_origin (hw : Cover p q I w k) : originAt p q k = (w.r:ℤ)+1-2*(w.high+1) := by
  have h₁ := hw.low
  have h₂ := hw.count
  rw [originAt,Column.high,Column.size,hw.pure,add_zero]
  omega

theorem exponent_power (hw : Cover p q I w k) (s : Table q) (π : Perm (Fin q)) :
    (∏ i, Y.y i ^ ((w.r:ℤ)+1)) * (∏ j, Y.y j ^ (-firstRow w f s (π.symm j))) *
      torusPower Y (fun j ↦ -lastRow w f s j) =
      torusPower Y (exponents s (originAt p q k) f π) := by
  rw [torusPower,torusPower,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← zpow_add₀ (Y.nz _),← zpow_add₀ (Y.nz _),exponents,covers_origin hw,
    firstRow,lastRow,distance,distance]
  congr 1
  omega

theorem cuts_iff (s : Table q) (π : Perm (Fin q)) :
    (∀ i, ¬cuts s i (π i)) ↔ Weak (s ∘ assign π) := by
  apply forall_congr'
  intro i
  exact not_lt

def lowerPart (w : Column) (f : ℤ → ℤ) (s : Table q) (Y : Torus q) :=
  torusPower Y (fun j ↦ -lastRow w f s j)

theorem residue_term (hw : Cover p q I w k) (s : Table q) (f : ℤ → ℤ) (π : Perm (Fin q)) :
    ε π * (∏ i, Laurent.residue Y (firstRow w f s i) (cuts s i) (π i)) *
      (Laurent.vand Y w.r).det * lowerPart w f s Y =
    if Weak (s ∘ assign π) then ε π *
      (torusPower Y (exponents s (originAt p q k) f π) * kostant Y) else 0 := by
  rw [residue_product _ _ _ _]
  by_cases hw' : Weak (s ∘ assign π)
  · rw [if_pos ((cuts_iff s π).mpr hw'),if_pos hw',← exponent_power Y hw,lowerPart]
    generalize hv : (Laurent.vand Y w.r).det = v
    have he := vand_cancel Y w.r
    rw [hv] at he
    linear_combination
      ε π * (∏ j, Y.y j ^ (-firstRow w f s (π.symm j))) *
        torusPower Y (fun j ↦ -lastRow w f s j) * he
  rw [if_neg (mt (cuts_iff s π).mp hw'),if_neg hw',mul_zero,zero_mul,zero_mul]

theorem residue_det (hw : Cover p q I w k) (s : Table q) (f : ℤ → ℤ) :
    (Laurent.residues Y (firstRow w f s) (cuts s)).det * (Laurent.vand Y w.r).det *
      lowerPart w f s Y =
    ∑ π : Perm (Fin q), if Weak (s ∘ assign π) then ε π *
      (torusPower Y (exponents s (originAt p q k) f π) * kostant Y) else 0 := by
  rw [determinant_sum,sum_mul,sum_mul]
  exact sum_congr rfl fun π _ ↦ residue_term Y hw s f π

/-! ## Lower alternation and Kostant's weight multiplicity formula -/

/-- Lower alternation at the dominant rearrangement of L, shifted by
δ and normalized with the sign of the longest permutation. -/
structure Weyl (q : ℕ) where
  K : Multiset ℤ → Multiset ℤ → ℂ
  triangular : Triangular K q
  take : Multiset ℤ → (Torus q → ℂ) →ₗ[ℂ] ℂ
  weight : ∀ L : Multiset ℤ, L.card = q → ∀ a : Fin q → ℤ,
    take L (fun Y ↦ torusPower Y a * kostant Y) = K L (enum a)

theorem lower_extraction (H : Weyl q) (hw : Cover p q I w k) (s : Table q)
    (f : ℤ → ℤ) (hl : L.card = q) :
    H.take L (fun Y ↦
      (Laurent.residues Y (firstRow w f s) (cuts s)).det * (Laurent.vand Y w.r).det *
      lowerPart w f s Y) =
    pairingSum s (contribution H.K (originAt p q k) f L) := by
  let R (π : Perm (Fin q)) : Torus q → ℂ := fun Y ↦
    torusPower Y (exponents s (originAt p q k) f π) * kostant Y
  let Z (π : Perm (Fin q)) := if Weak (s ∘ assign π) then ε π • R π else 0
  have he : (fun Y ↦ (Laurent.residues Y (firstRow w f s) (cuts s)).det *
      (Laurent.vand Y w.r).det * lowerPart w f s Y) = ∑ π, Z π := by
    funext Y
    rw [residue_det Y hw,Finset.sum_apply]
    apply sum_congr rfl
    intro π _
    unfold Z
    split <;> rfl
  rw [he,map_sum]
  apply sum_congr rfl
  intro π _
  unfold Z
  by_cases ht : Weak (s ∘ assign π)
  · rw [if_pos ht,if_pos ht,map_smul,smul_eq_mul]
    unfold R
    rw [H.weight _ hl,exponents_eq]
    rfl
  rw [if_neg ht,if_neg ht,map_zero]

def distanceList (w : Column) (f : ℤ → ℤ) (i : Fin w.r) :=
  distance w f (line w.high i)

theorem distances (hf : Inflation f) (w : Column) :
    StrictMono (distanceList w f) ∧ ∀ i, distanceList w f i ≤ (i.val:ℤ)+1 := by
  constructor
  · intro i j hij
    exact sub_lt_sub_left (hf.strict (line_anti _ hij)) _
  intro i
  have := hf.above (line w.high i)
  unfold distanceList distance
  unfold line at this ⊢
  omega

theorem line_mem (hw : w.s = 0) {x : ℤ} :
    x ∈ w.entries ↔ ∃ i : Fin w.r, x = line w.high i := by
  rw [Column.mem_entries,Column.high,Column.size,hw,add_zero]
  simp only [line]
  constructor
  · intro hx
    exact ⟨⟨(w.low+w.r-1-x).toNat,by omega⟩,by dsimp; omega⟩
  rintro ⟨i,rfl⟩
  omega

theorem Layout.distances (hs : Layout I s) (hw : Cover p q I w k) (f : ℤ → ℤ) :
    ∀ i, ∃ j, firstRow w f s i = distanceList w f j := by
  intro i
  have he : (upperAt s i).2 ∈ entries I := by
    rw [← cells_snd 0 I]
    exact Multiset.mem_map.mpr ⟨_,hs.mem (.inl i),rfl⟩
  obtain ⟨j,hj⟩ := (line_mem hw.pure).mp (covered hw.contains he)
  exact ⟨j,congrArg (distance w f) hj⟩

def extracted (P : Laurent q) (w : Column) (f : ℤ → ℤ) (s : Table q) (Y : Torus q) :=
  (Matrix.fromRows (P.sample Y (firstRow w f s) (distanceList w f) (cuts s))
    (P.tailRows Y (distanceList w f) (afterAll q))).det * lowerPart w f s Y

theorem extraction (H : Weyl q) (hw : Cover p q I w k) (hs : Layout I s)
    (hf : Inflation f) (hl : L.card = q) :
    H.take L (extracted P w f s) =
      pairingSum s (contribution H.K (originAt p q k) f L) := by
  rw [← lower_extraction H hw s f hl]
  apply congrArg
  funext Y
  rw [extracted,P.reduced _ _ _ _ (distances hf w).1 (distances hf w).2 (hs.distances hw f)]

end Upq.Aq.Pf

end
