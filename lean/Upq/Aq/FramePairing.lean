import Upq.Aq.CompactEuler
import Upq.Aq.Extension

/-! # The two Schur factors at a common upper block -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q a b n m : ℕ} {J : Columns} {G : UnitaryPair p q}
  {X Y : Representations.{0} G.pair} {M : ℤ} {x y : Row}
namespace Rectangles.Frame
open Two

abbrev Parts (p : ℕ) := Part p p × Part p p

def left (a : Part p p) : Row := List.ofFn fun i : Fin p ↦ a.f i
def right (a : Part p p) : Row := List.ofFn fun i : Fin p ↦ -a.f i.rev

theorem partitions (t : Parts p) : Row.Partitions (left t.1) (right t.2) p := by
  refine ⟨List.length_ofFn,List.length_ofFn,⟨Row.Label.decreasing ?_,?_⟩,
    ⟨Row.Label.decreasing ?_,?_⟩⟩
  · exact fun _ _ h ↦ t.1.dec h
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact t.1.nonneg _
  · exact fun i j h ↦ neg_le_neg (t.2.dec (by simp only [Fin.val_rev]; omega))
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    simpa using t.2.nonneg i.rev

theorem ext {u v : Parts p} (h : left u.1 = left v.1) (h' : right u.2 = right v.2) : u = v := by
  refine Prod.ext (Part.eq_of_values fun i ↦ congrFun (List.ofFn_injective h) i) (Part.eq_of_values ?_)
  intro i
  simpa using congrFun (List.ofFn_injective h') i.rev

def extend (f : Fin p → ℤ) (h : Antitone f) (hn : ∀ i, 0 ≤ f i) : Part p p where
  f i := if hi : i < p then f ⟨i,hi⟩ else 0
  nonneg := by intro i; split; exact hn _; exact le_rfl
  dec := by
    intro i j hij
    dsimp only
    by_cases hj : j < p
    · rw [dif_pos hj,dif_pos (hij.trans_lt hj)]
      exact h (show (⟨i,hij.trans_lt hj⟩ : Fin p) ≤ ⟨j,hj⟩ from hij)
    rw [dif_neg hj]
    split
    · exact hn _
    exact le_rfl
  pad := by intro i hi; rw [dif_neg (by omega)]

theorem realize {l r : Row} (h : Row.Partitions l r p) :
    ∃ t : Parts p, left t.1 = l ∧ right t.2 = r := by
  obtain ⟨u,rfl,hu⟩ := Row.exists_weight h.1 h.2.2.1.1
  obtain ⟨v,rfl,hv⟩ := Row.exists_weight h.2.1 h.2.2.2.1
  refine ⟨⟨extend u hu (fun i ↦ h.2.2.1.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)),
    extend (fun i ↦ -v i.rev) (fun i j hij ↦ neg_le_neg (hv (by simp only [Fin.le_def,Fin.val_rev]; omega))) ?_⟩,?_,?_⟩
  · intro i
    have h₁ := h.2.2.2.2 _ (List.mem_ofFn.mpr ⟨i.rev,rfl⟩)
    omega
  · simp [left,extend]
  · unfold right
    congr 1
    funext i
    dsimp only [extend]
    rw [dif_pos i.rev.isLt,Fin.rev_rev,neg_neg]

section
variable {hn : 0 < p+q} {ha : 0 < 0+p}
  {H : UnitaryPair p (q+2*p)} {Y' : Representations.{0} H.pair}

section
/-! ## The two matrix spaces in the lower enlargement -/

def system (p q : ℕ) (M : ℤ) (hn : 0 < p+q) (ha : 0 < 0+p) :
    System (frame p q 0 p M hn ha) where
  first := ⟨⟨1,by simp [frame]⟩,⟨0,by simp [frame]⟩,by change (1:Fin 3) ≠ 0; decide⟩
  second := ⟨⟨1,by simp [frame]⟩,⟨2,by simp [frame]⟩,by change (1:Fin 3) ≠ 2; decide⟩
  distinct := Or.inr (by change (0:Fin 3) ≠ 2; decide)
  covers := by
    intro i j hne hu hd
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> simp [frame] at hne hu ⊢

def source (G : UnitaryPair p q) (X : Representations.{0} G.pair) (M : ℤ)
    (hn : 0 < p+q) (ha : 0 < 0+p) : Input (frame p q 0 p M hn ha) :=
  .factor ⟨1,by simp [frame]⟩ G X

local notation "cols" => frame p q 0 p M hn ha
local notation "i₀" => (0 : Fin 3)
local notation "i₁" => (1 : Fin 3)
local notation "i₂" => (2 : Fin 3)

local notation "spaces" => system p q M hn ha

theorem realizes {P : Parabolic H cols} {Z : Representations.{0} P.pair}
    (h : Product M hn ha G H P X Z) (hc : X.IsHarishChandra) :
    (source G X M hn ha).realizes P Z := by
  exact ⟨rfl,rfl,hc,h⟩

theorem apart : Apart (system p q M hn ha) (source G X M hn ha) := by
  exact ⟨fun _ ↦ rfl,fun he ↦ False.elim ((show i₀ ≠ i₂ by decide) he)⟩

theorem split (h : a = p) (h' : b = q+2*p) : Split cols (Cauchy.groups p q a b) := by
  refine ⟨by simp [upper,frame,h],by simp [lower,frame,h']; omega,?_,?_⟩
  · intro k i hi hj
    change Fin 3 at k
    fin_cases k <;> simp [upper,frame,Cauchy.groups] at *; omega
  · intro k i hi hj
    change Fin 3 at k
    fin_cases k <;> simp [lower,frame,Cauchy.groups] at * <;> split_ifs <;> omega

theorem left_top (t : Parts p) : tops spaces t i₀ = [] := by
  simp [tops,frame]

theorem right_top (t : Parts p) : tops spaces t i₂ = [] := by
  simp [tops,frame]

theorem left_bottom (t : Parts p) :
    bots spaces t i₀ = Row.bump (M+p) (left t.1) := by
  simp [bots,Row.bump,left,botBase,frame,system,Space.atBottom,Space.lowerWeight,weight,
    exponent,rank,Column.size,upper,List.map_ofFn,Function.comp_def,add_comm]

theorem right_bottom (t : Parts p) :
    bots spaces t i₂ = Row.bump (-(M+p)) (right t.2) := by
  simp [bots,Row.bump,right,botBase,frame,system,Space.atBottom,Space.lowerWeight,weight,
    exponent,rank,upper,List.map_ofFn,Function.comp_def,Fin.val_rev,
    Nat.sub_sub,add_comm]
  funext i
  rw [sub_eq_add_neg]
end

section
local notation "cols" => frame p q 0 p M hn ha
local notation "i₀" => (0 : Fin 3)
local notation "i₁" => (1 : Fin 3)
local notation "i₂" => (2 : Fin 3)
local notation "spaces" => system p q M hn ha
local notation "dataX" => source G X M hn ha

/-! ## Extraction of the outer partitions and the middle weight -/

theorem fit_eq (t : Parts p) :
    Fits spaces dataX x y t ↔
    y.take p = Row.bump (M+p) (left t.1) ∧
    (y.drop (p+q)).take p = Row.bump (-(M+p)) (right t.2) := by
  have h₁ : piece cols i₀ x y = ([],y.take p) := by simp [piece,frame,upper,lower]
  have h₂ : piece cols i₂ x y = ([],(y.drop (p+q)).take p) := by simp [piece,frame,upper,lower]
  constructor
  · intro hf
    have l := hf i₀ (by change some i₁ ≠ some i₀; decide)
    have r := hf i₂ (by change some i₁ ≠ some i₂; decide)
    rw [h₁,left_top,left_bottom] at l
    rw [h₂,right_top,right_bottom] at r
    exact ⟨(Prod.mk.inj l).2,(Prod.mk.inj r).2⟩
  rintro ⟨l,r⟩ i hi
  have hn' : i ≠ i₁ := fun h ↦ hi (congrArg some h.symm)
  have hi' : i = i₀ ∨ i = i₂ :=
    (by decide : ∀ j : Fin 3, j ≠ 1 → j = 0 ∨ j = 2) i hn'
  rcases hi' with rfl|rfl
  · rw [h₁,left_top,left_bottom,l]
  rw [h₂,right_top,right_bottom,r]

theorem sole {t s : Parts p} (h : Fits spaces dataX x y t)
    (h' : Fits spaces dataX x y s) : t = s := by
  obtain ⟨h₁,h₂⟩ := (fit_eq t).mp h
  obtain ⟨h₃,h₄⟩ := (fit_eq s).mp h'
  apply ext
  · exact List.map_injective_iff.mpr (fun _ _ he ↦ add_right_cancel he) (h₁.symm.trans h₃)
  · exact List.map_injective_iff.mpr (fun _ _ he ↦ add_right_cancel he) (h₂.symm.trans h₄)

theorem target {t : Parts p} (hy : y.length = q+2*p) (h : Fits spaces dataX x y t) :
    y = Row.target (M+p) (left t.1) ((y.drop p).take q) (right t.2) := by
  obtain ⟨h₁,h₂⟩ := (fit_eq t).mp h
  rw [List.take_of_length_le (by simp [hy]; omega)] at h₂
  rw [Row.target,Row.triple,← h₁,← h₂,← List.drop_drop,List.append_assoc,
    List.take_append_drop,List.take_append_drop]

theorem fits {v : Row} {t : Parts p} (hv : v.length = q)
    (he : y = Row.target (M+p) (left t.1) v (right t.2)) : Fits spaces dataX x y t := by
  apply (fit_eq t).mpr
  have h₁ := (partitions t).1
  have h₂ := (partitions t).2.1
  rw [he,Row.target,Row.triple]
  constructor
  · rw [List.append_assoc,List.take_append_of_le_length (by simp [Row.bump,h₁])]
    exact List.take_of_length_le (by simp [Row.bump,h₁])
  rw [List.drop_append_of_le_length (by simp [Row.bump,h₁,hv]),List.drop_of_length_le
    (by simp [Row.bump,h₁,hv]), List.nil_append]
  exact List.take_of_length_le (by simp [Row.bump,h₂])

/-! ## The determinant cancels on the shared factor -/

theorem shared (hx : x.length = p) :
    untwist cols i₁ x y = (x,(y.drop p).take q) := by
  have ht : topBase cols i₁ = 0 := by
    simp [topBase,frame,exponent,lower,rank,Column.size]
  have hb : botBase cols i₁ = 0 := by
    simp [botBase,frame,exponent,upper,rank,Column.size]
  unfold untwist
  rw [ht,hb]
  simp [piece,Row.bump,frame,upper,lower,List.take_of_length_le hx.le]

theorem first_dual (t : Parts p) :
    dual (spaces).first t.1 i₁ = (left t.1,List.replicate q 0) := by
  simp [dual,dualWeight,Space.upperWeight,Space.lowerWeight,weight,system,frame,left]
  funext i
  congr 1
  omega

theorem second_dual (t : Parts p) :
    dual (spaces).second t.2 i₁ = (right t.2,List.replicate q 0) := by
  simp [dual,dualWeight,Space.upperWeight,Space.lowerWeight,weight,system,frame,right,Fin.val_rev,Nat.sub_sub,Nat.add_comm]

theorem inner (t : Parts p) (hx : x.length = p) :
    interior spaces x y t dataX =
    adjoint G X (x,(y.drop p).take q) (left t.1,List.replicate q 0)
      (right t.2,List.replicate q 0) := by
  change adjoint G X (untwist cols i₁ x y) (dual (spaces).first t.1 i₁)
    (dual (spaces).second t.2 i₁) = _
  rw [shared hx,first_dual t,second_dual t]

theorem zeros {μ : Fin q → ℝ} :
    Row.Label (List.replicate q 0) μ ↔ ∀ i, μ i = 0 := by
  have hv : Row.Label (List.replicate q 0) (fun _ : Fin q ↦ 0) :=
    ⟨fun _ ↦ 0,by simp,fun _ ↦ by simp⟩
  exact ⟨fun h ↦ congrFun (h.equal hv), fun h ↦ by rw [funext h]; exact hv⟩

theorem middle_target {l r v : Row} (hl : l.length = p) (hv : v.length = q)
    (he : y = Row.target (M+p) l v r) :
    (y.drop p).take q = v := by
  have hw : (Row.bump (M+p) l).length = p := by simp [Row.bump,hl]
  rw [he,Row.target,Row.triple,List.append_assoc,
    show (Row.bump (M+p) l ++ (v ++ Row.bump (-(M+(p:ℤ))) r)).drop p = v ++ Row.bump (-(M+p)) r by
      simpa only [hw] using (List.drop_left (l₁ := Row.bump (M+p) l) (l₂ := v ++ Row.bump (-(M+p)) r))]
  rw [List.take_append_of_le_length hv.ge,List.take_of_length_le hv.le]

/-! ## Compact Euler pairing of the lower enlargement -/

theorem global (hx : x.length = p) (hy : y.length = q+2*p) :
    (∑ᶠ t : Parts p, summand spaces dataX x y t) = Cauchy.value G X (M+p) x y := by
  by_cases he : Nonempty (Cauchy.Labels p q (M+p) x y)
  · obtain ⟨u⟩ := he
    obtain ⟨t,hl,hr⟩ := realize u.parts
    have hu := u.target
    rw [← hl,← hr] at hu
    have hv := (u.bottom.sorted u.ξ.property.2.1).1
    have hf : Fits spaces dataX x y t := fits hv hu
    rw [Cauchy.value_eq u]
    refine Eq.trans (finsum_eq_single (fun s : Parts p ↦ summand spaces dataX x y s) t ?_) ?_
    · intro s hs
      exact if_neg (fun h ↦ hs (sole h hf))
    · unfold summand
      rw [if_pos hf,inner t hx,hl,hr,middle_target u.parts.1 hv u.target]
      exact adjoint_eq ⟨u.ξ,u.α,u.β,⟨u.top,u.bottom⟩,
        ⟨u.left,zeros.mpr u.low⟩,⟨u.right,zeros.mpr u.high⟩⟩
  rw [Cauchy.value,dif_neg he]
  apply finsum_eq_zero_of_forall_eq_zero
  intro t
  unfold summand
  split
  · rename_i hf
    rw [inner t hx]
    unfold adjoint
    apply dif_neg
    rintro ⟨u⟩
    exact he ⟨⟨_,_,_,u.test,u.left,u.right,target hy hf,partitions t,
      u.hw.1,u.hw.2,u.hu.1,zeros.mp u.hu.2,u.hv.1,zeros.mp u.hv.2⟩⟩
  exact rfl

theorem equals (ha' : a = p) (hb : b = q+2*p) :
    @coefficients a b _ spaces dataX = Cauchy.coefficients G X (M+p) := by
  funext z
  exact global (List.length_ofFn.trans ha') (List.length_ofFn.trans hb)

theorem pairing {P : Parabolic H cols} {Z : Representations.{0} P.pair}
    (hc : X.IsHarishChandra) (hy : Y'.IsHarishChandra) (hp : Product M hn ha G H P X Z)
    (hz : Concentrated P Z)
    (he : Nonempty (Y' ≅ (P.N.rightInductionFunctor H.algebraic.preservesBracket P.N.degree).obj Z)) :
    Cauchy.Pairing G X H Y' (M+p) := by
  intro μ x y hx hv
  have hx' := (hx.sorted μ.property.1).1
  have hy' := (hv.sorted μ.property.2.1).1
  rw [← equals (M := M) (hn := hn) (ha := ha) hx' hy']
  exact External.compact_euler spaces dataX (realizes hp hc) apart hz hy he
    (split hx' hy') μ (by simpa using hx) (by simpa using hv)
end
end

end Rectangles.Frame
end Upq.Aq

end
