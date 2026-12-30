import RimProbeDuoInside

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y v : V} {S : Finset V}
variable {p q : Fin 5 → V} {f : V → Hue}

variable [Fintype V]

theorem FiveDuo.impossible (h : FiveDuo R S x p q) (a b : Hue)
    (v : Kempe.Proper (putTwo (outOf R (duoSet x p)) (duoSix p q)) (writeBoth f a b)) : False := by
  apply h.graph.failure
  apply palette_iff.mpr
  refine ⟨writeBoth f a b ∘ intoDuo x (p 1),fun i j e => ?_⟩
  by_cases r : i ∈ duoSet x p
  · exact v (h.inside r e)
  by_cases s : j ∈ duoSet x p
  · exact (v (h.inside s (h.graph.simple.back _ _ e))).symm
  apply v
  rw [intoDuo.other r,intoDuo.other s]
  exact ⟨e,r,s⟩

omit [Fintype V] in
lemma FiveDuo.avoid (h : FiveDuo R S x p q)
    (e : Kempe.Adj (outOf R (duoSet x p)) y v) : R y v ∧ v ≠ x ∧ v ≠ p 1 := by
  obtain ⟨a,b⟩ : R y v ∧ v ∉ duoSet x p :=
    e.elim (fun t => ⟨t.1,t.2.2⟩) (fun t => ⟨h.graph.simple.back _ _ t.1,t.2.1⟩)
  exact ⟨a,not_or.mp (mt in_duo.mpr b)⟩

theorem FiveDuo.thin (h : FiveDuo R S x p q)
    (l : (friends R S (p 0)).card = 5) (r : (friends R S (p 2)).card = 5) :
    let u := duoSix p q
    let G := outOf R (duoSet x p)
    Thin G (u 2) (u 1) (u 3) ∧ Thin G (u 5) (u 0) (u 4) := by
  refine ⟨⟨q 3,fun v e => ?_⟩,⟨q 0,fun v e => ?_⟩⟩
  · obtain ⟨t,m,n⟩ := h.avoid e
    rcases outer_five h.fan (by decide) h.graph h.off r t with a|a|a|a|a
    · exact .inr (.inl a)
    · exact .inr (.inr a)
    · exact (m a).elim
    · exact (n a).elim
    exact .inl a
  obtain ⟨t,m,n⟩ := h.avoid e
  rcases outer_five h.fan (by decide) h.graph h.off l t with a|a|a|a|a
  · exact .inr (.inr a)
  · exact .inr (.inl a)
  · exact (m a).elim
  · exact .inl a
  exact (n a).elim
end Frontier

end Xinghan.Plane
