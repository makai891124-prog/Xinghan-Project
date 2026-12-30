import MixPiece

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


variable {z : D → ℚ}

def regular (h : G.PlainCubic) (z : D → ℚ) :=
  ∀ i, ∃ u, Integral (net h) u ∧ ∀ x, site G x = i → z x = u x

lemma Integral.regular_all (t : Integral (net h) z) : regular h z :=
  fun _ => ⟨_,t,fun _ _ => rfl⟩

lemma regular.pieces (r : regular h u) (t : regular h v) (Z : Set (Site G)) :
    regular h (piece G Z u v) := by
  intro i
  by_cases d : i ∈ Z
  · obtain ⟨w,a,b⟩ := t i
    exact ⟨_,a,fun x e => by rw [piece,e,ite_eq_left d];exact b x e⟩
  obtain ⟨w,a,b⟩ := r i
  exact ⟨_,a,fun x e => by rw [piece,e,ite_eq_right d];exact b x e⟩

lemma regular.whole (r : regular h z) (e : ∀ x, z (G.edge x) = z x) :
    Integral (net h) z := by
  refine ⟨⟨?_,e,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨u,a,b⟩ := r (site G x)
    rw [b x rfl]
    exact a.nn _
  · intro x k
    obtain ⟨u,a,b⟩ := r (site G x)
    rw [b x rfl]
    exact a.loop x k
  · intro i
    obtain ⟨u,a,b⟩ := r i
    rw [load_here (L:=net h) (i:=i) z u b,a.vertex]
  intro x
  obtain ⟨u,a,b⟩ := r (site G x)
  rw [b x rfl]
  exact a.binary _

lemma compatible {A : Type} {l r : D → A} (q : Bank G U p)
    (a : ∀ x, site G x ∈ U → site G (G.edge x) ∈ U → l (G.edge x) = l x)
    (b : ∀ x, site G x ∉ U → site G (G.edge x) ∉ U → r (G.edge x) = r x)
    (s : ∀ i, l (p i) = r (G.edge (p i))) (h : G.Plain) (x : D) :
    (if site G (G.edge x) ∈ U then l (G.edge x) else r (G.edge x)) =
    (if site G x ∈ U then l x else r x) := by
  by_cases e : site G x ∈ U
  · rw [ite_eq_left e]
    split
    next f => exact a x e f
    next f =>
      obtain ⟨i,g⟩ := q.all x ⟨e,f⟩
      rw [←g,s]
  rw [ite_eq_right e]
  split
  next f =>
    obtain ⟨i,g⟩ := q.all (G.edge x) ⟨f,by rw [G.plain_eq h];exact e⟩
    have z := s i
    rw [g,G.plain_eq h] at z
    exact z
  next f => exact b x e f

end Marginal

end Xinghan.Plane
