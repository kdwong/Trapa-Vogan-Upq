import Upq.Aq.Cauchy
import Upq.Aq.Blattner

/-! # Isolation of the desired term in the compact Euler sum -/

noncomputable section
open ClassicalFPP

namespace Upq.Aq
variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {H : UnitaryPair p (q+2*p)} {Y : Representations.{0} H.pair}
  {l r x y : Row} {b : ℤ}

def Row.target (b : ℤ) (l y r : Row) : Row :=
  Row.triple (Row.bump b l) y (Row.bump (-b) r)

theorem Cauchy.rows (h : Cauchy G X x y l r) :
    Row.Partitions l r p ∧ (x.length = p ∧ x.Decreasing) ∧ (y.length = q ∧ y.Decreasing) := by
  obtain ⟨hp,ξ,_,_,_,_,hx,hy,_⟩ := h
  exact ⟨hp,hx.sorted ξ.property.1,hy.sorted ξ.property.2.1⟩

theorem Row.Partitions.ends (h : Row.Partitions l r p) (b : ℤ) :
    Upper (bump b l) b ∧ Lower (bump (-b) r) b := by
  obtain ⟨_,_,⟨hl,hl'⟩,⟨hr,hr'⟩⟩ := h
  exact ⟨upper_bump hl hl' b, lower_bump hr (by simpa using hr') b⟩

theorem Cauchy.levi (h : Cauchy G X x y l r) (b : ℤ) :
    Row.LeviDominant (Row.target b l y r) p (p+q) b := by
  obtain ⟨hp,_,hy⟩ := h.rows
  obtain ⟨ha,hb⟩ := hp.ends b
  simpa only [Row.target, Row.bump,List.length_map,hp.1,hy.1] using Row.levi ha hy.2 hb

theorem Cauchy.window (h : Cauchy G X x y l r) (hb : 0 ≤ b) (hy : Row.Bound y b) :
    (Row.target b l y r).length = q+2*p ∧ Row.Decreasing (Row.target b l y r) ∧
    Row.Window (Row.target b l y r) p (p+q) b := by
  obtain ⟨hp,_,hr⟩ := h.rows
  obtain ⟨ha,hc⟩ := hp.ends b
  refine ⟨?_, Row.sorted_triple hb ha hr.2 hy hc, ?_⟩
  · simp only [Row.target,Row.triple,Row.bump,List.length_append,List.length_map,hp.1,hp.2.1,hr.1]
    omega
  · simpa only [Row.target, Row.bump,List.length_map,hp.1,hr.1] using Row.window hb ha hy hc

abbrev Weyl (x : Row) := Equiv.Perm (Fin x.length)

def sgn {x : Row} (σ : Weyl x) : ℤ := (Equiv.Perm.sign σ : ℤ)

/-- The unrestricted compact Euler formula, after Cauchy decomposition
of the two noncompact matrix blocks. T is the tensor multiplicity on
the right hand side of (115). Only its support is used. -/
def Euler (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (H : UnitaryPair p (q+2*p)) (Y : Representations.{0} H.pair) (b : ℤ) : Prop :=
  ∀ x y : Row, x.length = p → y.length = q+2*p → x.Decreasing → y.Decreasing →
  ∃ T : Weyl x → Weyl y → ℕ,
    (Occurs H Y x y ↔ 0 < ∑ σ, ∑ τ, sgn σ * sgn τ * (T σ τ : ℤ)) ∧
    ∀ σ τ, 0 < T σ τ ↔
      ∃ u v l r : Row, Row.Dot x u σ ∧ Row.Dot y (Row.target b l v r) τ ∧ Cauchy G X u v l r

theorem Euler.contributes (h : Euler G X H Y b) (hc : Cauchy G X x y l r)
    (hb : 0 ≤ b) (hy : Row.Bound y b) :
    Occurs H Y x (Row.target b l y r) := by
  obtain ⟨hlen,hd,hw⟩ := hc.window hb hy
  obtain ⟨_,⟨hp,hx⟩,_⟩ := hc.rows
  obtain ⟨T,he,ht⟩ := h x _ hp hlen hx hd
  have h₀ : 0 < T 1 1 := (ht 1 1).mpr ⟨_,_,_,_,Row.Dot.refl _,Row.Dot.refl _,hc⟩
  have only (σ τ) (hpos : 0 < T σ τ) : σ = 1 ∧ τ = 1 := by
    obtain ⟨u,v,l',r',hu,hv,h'⟩ := (ht σ τ).mp hpos
    exact ⟨hu.dominant hx h'.rows.2.1.2, Row.window_identity hv hd hw (h'.levi b)⟩
  apply he.mpr
  rw [Blattner.identity_sum]
  · simpa [sgn] using h₀
  intro σ τ hne
  have hz := Nat.eq_zero_of_not_pos (fun hp ↦ hne (only σ τ hp))
  simp [hz]

end Upq.Aq
