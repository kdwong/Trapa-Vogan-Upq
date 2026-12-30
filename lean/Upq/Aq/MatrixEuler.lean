import Upq.Aq.ThreeRows
import Upq.Aq.Blattner

/-! # The compact tensor multiplicity in the lower enlargement -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq
variable {p q n a d : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {x y l r : Row} {b : ℤ} {α β ξ δ μ : Dominant p q}

theorem positive_multiplicity (hc : X.IsHarishChandra) (μ : Dominant p q) :
    0 < G.multiplicity X μ ↔ G.Occurs X μ :=
  (G.occurs_iff_positive X hc μ).symm

theorem Row.Label.equal {u v : Fin n → ℝ} (hu : x.Label u) (hv : x.Label v) : u = v := by
  obtain ⟨a,rfl,ha⟩ := hu
  obtain ⟨b,hb,hv⟩ := hv
  obtain rfl := List.ofFn_injective hb
  exact funext fun i ↦ (ha i).trans (hv i).symm

theorem pair_eq (hu : α.val.top = β.val.top) (hv : α.val.bottom = β.val.bottom) : α = β := by
  apply Subtype.ext
  exact congrArg₂ UnitaryWeight.mk hu hv

namespace Cauchy

def types (G : UnitaryPair p q) (α β : Dominant p q) :=
  (Upq.External.cartanProduct G α β).1.toFinset

@[simp] theorem mem_types :
    δ ∈ types G α β ↔ 0 < G.tensorMultiplicity α β δ :=
  Set.Finite.mem_toFinset _

/-- Compact tensor adjunction with two Schur factors. Both sums
have finite support, for every fixed compact test and partitions. -/
def multiplicity (G : UnitaryPair p q) (X : Representations.{0} G.pair) (ξ α β : Dominant p q) :=
  ∑ δ ∈ types G α β, ∑ μ ∈ types G ξ δ,
    G.tensorMultiplicity α β δ * G.tensorMultiplicity ξ δ μ * G.multiplicity X μ

theorem multiplicity_pos (hc : X.IsHarishChandra) :
    0 < multiplicity G X ξ α β ↔ ∃ δ μ,
      0 < G.tensorMultiplicity α β δ ∧ 0 < G.tensorMultiplicity ξ δ μ ∧ G.Occurs X μ := by
  have pos {s : Finset (Dominant p q)} {f : Dominant p q → ℕ} :
      0 < ∑ i ∈ s, f i ↔ ∃ i ∈ s, 0 < f i :=
    sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)
  simp only [multiplicity,pos,mem_types]
  constructor
  · rintro ⟨δ,hδ,μ,hμ,hm⟩
    exact ⟨δ,μ,hδ,hμ,(positive_multiplicity hc μ).mp (Nat.pos_of_mul_pos_left hm)⟩
  rintro ⟨δ,μ,hδ,hμ,ho⟩
  exact ⟨δ,hδ,μ,hμ,Nat.mul_pos (Nat.mul_pos hδ hμ) ((positive_multiplicity hc μ).mpr ho)⟩

/-- A compact type of the three-factor Levi determines both Cauchy
partitions and the compact type on the middle factor. -/
structure Labels (p q : ℕ) (b : ℤ) (x y : Row) where
  l : Row
  r : Row
  v : Row
  ξ : Dominant p q
  α : Dominant p q
  β : Dominant p q
  target : y = Row.target b l v r
  parts : Row.Partitions l r p
  top : x.Label ξ.val.top
  bottom : v.Label ξ.val.bottom
  left : l.Label α.val.top
  low : ∀ j, α.val.bottom j = 0
  right : r.Label β.val.top
  high : ∀ j, β.val.bottom j = 0

theorem equal (u v : Labels p q b x y) : u.ξ = v.ξ ∧ u.α = v.α ∧ u.β = v.β := by
  have he := u.target.symm.trans v.target
  unfold Row.target Row.triple at he
  have hl := u.parts.1
  have hr := v.parts.1
  have hum := (u.bottom.sorted u.ξ.property.2.1).1
  have hvm := (v.bottom.sorted v.ξ.property.2.1).1
  obtain ⟨h₁,h₂⟩ := List.append_inj he (by simp [Row.bump,hl,hr,hum,hvm])
  obtain ⟨h₃,h₄⟩ := List.append_inj h₁ (by simp [Row.bump,hl,hr])
  have h₅ : u.r = v.r := (List.map_inj_right (fun _ _ h ↦ add_right_cancel h)).mp h₂
  have h₆ : u.l = v.l := (List.map_inj_right (fun _ _ h ↦ add_right_cancel h)).mp h₃
  exact ⟨pair_eq (u.top.equal v.top) (u.bottom.equal (h₄.symm ▸ v.bottom)),
    pair_eq (u.left.equal (h₆.symm ▸ v.left)) (funext fun j ↦ (u.low j).trans (v.low j).symm),
    pair_eq (u.right.equal (h₅.symm ▸ v.right)) (funext fun j ↦ (u.high j).trans (v.high j).symm)⟩

def value (G : UnitaryPair p q) (X : Representations.{0} G.pair) (b : ℤ) (x y : Row) : ℕ :=
  if h : Nonempty (Labels p q b x y) then
    let u := Classical.choice h
    multiplicity G X u.ξ u.α u.β
  else 0

theorem value_eq (u : Labels p q b x y) :
    value G X b x y = multiplicity G X u.ξ u.α u.β := by
  have h : Nonempty (Labels p q b x y) := ⟨u⟩
  obtain ⟨hξ,hα,hβ⟩ := equal (Classical.choice h) u
  simp only [value,dif_pos h,hξ,hα,hβ]

theorem value_pos (hc : X.IsHarishChandra) :
    0 < value G X b x y ↔ ∃ v l r, y = Row.target b l v r ∧ Cauchy G X x v l r := by
  constructor
  · intro h
    by_cases he : Nonempty (Labels p q b x y)
    · obtain ⟨u⟩ := he
      rw [value_eq u,multiplicity_pos hc] at h
      obtain ⟨δ,μ,hh⟩ := h
      exact ⟨u.v,u.l,u.r,u.target,u.parts,u.ξ,u.α,u.β,δ,μ,u.top,u.bottom,u.left,u.low,
        u.right,u.high,hh⟩
    simp [value,he] at h
  rintro ⟨v,l,r,he,hp,ξ,α,β,δ,μ,hx,hv,hl,h₁,hr,h₂,hm⟩
  let u : Labels p q b x y := ⟨l,r,v,ξ,α,β,he,hp,hx,hv,hl,h₁,hr,h₂⟩
  rw [value_eq u,multiplicity_pos hc]
  exact ⟨δ,μ,hm⟩

/-- The upper compact row is a single group. The lower compact row
has lengths p, q, p in that order. -/
def groups (p q a d : ℕ) : Blattner.Groups a d :=
  ⟨fun _ ↦ 1, fun i ↦ if i.val < p then 0 else if i.val < p+q then 1 else 2⟩

def coefficients (G : UnitaryPair p q) (X : Representations.{0} G.pair) (b : ℤ)
    (z : Blattner.Weight a d) :=
  value G X b (List.ofFn z.1) (List.ofFn z.2)

theorem supported (hc : X.IsHarishChandra) :
    Blattner.Supported (groups p q a d) (coefficients G X b) := by
  intro z h
  obtain ⟨v,l,r,he,hc'⟩ := (value_pos hc).mp (Nat.pos_of_ne_zero h)
  have ht := hc'.rows.2.1.2
  have hb := hc'.levi b
  rw [← he] at hb
  constructor
  · intro i j hij _
    have hi : i.val < (List.ofFn z.1).length := by simp
    have hj : j.val < (List.ofFn z.1).length := by simp
    simpa using List.pairwise_iff_getElem.mp ht _ _ hi hj hij
  intro i j hij heq
  have hi : i.val < (List.ofFn z.2).length := by simp
  have hj : j.val < (List.ofFn z.2).length := by simp
  have hs : j.val < p ∨ (p ≤ i.val ∧ j.val < p+q) ∨ p+q ≤ i.val := by
    simp only [groups] at heq
    split_ifs at heq <;> omega
  simpa using hb.2 i.val j.val hi hj hij hs

end Cauchy

section
/-! ## Compact Euler pairing for the three lower groups -/

variable {H : UnitaryPair p (q+2*p)} {Y : Representations.{0} H.pair}

theorem Row.exists_weight (hl : x.length = n) (hx : x.Decreasing) :
    ∃ a : Fin n → ℤ, List.ofFn a = x ∧ Antitone a := by
  subst n
  refine ⟨x.get,List.ofFn_get _,?_⟩
  intro i j h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact List.pairwise_iff_getElem.mp hx _ _ i.isLt j.isLt h

theorem exists_label (hl : x.length = p) (hk : y.length = q)
    (hx : x.Decreasing) (hy : y.Decreasing) :
    ∃ μ : Dominant p q, x.Label μ.val.top ∧ y.Label μ.val.bottom := by
  obtain ⟨u,hu,hu'⟩ := Row.exists_weight hl hx
  obtain ⟨v,hv,hv'⟩ := Row.exists_weight hk hy
  exact ⟨⟨⟨fun i ↦ u i,fun j ↦ v j⟩,fun _ _ h ↦ Int.cast_le.mpr (hu' h),
    fun _ _ h ↦ Int.cast_le.mpr (hv' h),fun _ ↦ ⟨_,rfl⟩,fun _ ↦ ⟨_,rfl⟩⟩,
    ⟨u,hu,fun _ ↦ rfl⟩,⟨v,hv,fun _ ↦ rfl⟩⟩

theorem occurs_at (hc : X.IsHarishChandra) (hx : x.Label μ.val.top) (hy : y.Label μ.val.bottom) :
    Occurs G X x y ↔ 0 < G.multiplicity X μ := by
  rw [positive_multiplicity hc]
  constructor
  · rintro ⟨ν,h₁,h₂,h⟩
    have he : ν = μ := pair_eq (h₁.equal hx) (h₂.equal hy)
    exact he ▸ h
  exact fun h ↦ ⟨μ,hx,hy,h⟩

theorem Row.dot_iff (σ : Weyl x) :
    x.Dot y σ ↔ List.ofFn (Blattner.dot x.get σ) = y := by
  constructor
  · rintro ⟨he,h⟩
    apply List.ext_getElem (by simpa using he)
    intro i hi hj
    have hu : i < x.length := hj.trans_eq he.symm
    rw [List.getElem_ofFn]
    exact (h ⟨i,hu⟩ hj).symm
  rintro rfl
  refine ⟨by simp,fun i _ ↦ ?_⟩
  rw [List.getElem_ofFn]
  rfl

namespace Cauchy

def Pairing (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (H : UnitaryPair p (q+2*p)) (Y : Representations.{0} H.pair) (b : ℤ) : Prop :=
  ∀ (μ : Dominant p (q+2*p)) (x y : Row), x.Label μ.val.top → y.Label μ.val.bottom →
    Blattner.EulerPairing (groups p q x.length y.length) (x.get,y.get)
      (coefficients G X b) (H.multiplicity Y μ)

theorem euler (hc : X.IsHarishChandra) (hy : Y.IsHarishChandra)
    (h : Pairing G X H Y b) : Euler G X H Y b := by
  intro x y hl hk hx hy'
  obtain ⟨μ,h₁,h₂⟩ := exists_label hl hk hx hy'
  refine ⟨fun σ τ ↦ coefficients G X b (Blattner.dot x.get σ,Blattner.dot y.get τ),?_,?_⟩
  · rw [occurs_at hy h₁ h₂,← Int.natCast_pos,
      (h μ x y h₁ h₂).blattner (supported hc)]
    rfl
  intro σ τ
  dsimp only [coefficients]
  rw [value_pos hc]
  simp only [Row.dot_iff]
  constructor
  · rintro ⟨v,l,r,hm⟩
    exact ⟨_,v,l,r,rfl,hm⟩
  rintro ⟨_,v,l,r,rfl,hm⟩
  exact ⟨v,l,r,hm⟩

end Cauchy
end

end Upq.Aq

end
