import MixSeparate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


open Fin.CommRing
variable {f g l r : D → Bit}


variable [Fintype I]

theorem Twin.valid (hp : G.Planar) (q : Bank G U p) (m : Wide h p u)
    (n : ∀ i, ∃ w, Narrow h p w i) (y : Twin h U p u a b c d)
    (r : TracePair G p f a b) : Leg (attainable h U p u)
      (fun _ _ i => f (p i)) a b c d := by
  obtain ⟨v,W,s,t⟩ := y
  refine ⟨⟨_,_,s⟩,⟨_,_,t⟩,?_⟩
  obtain ⟨f₁,l,x⟩ := s.lift hp q m n
  obtain ⟨f₂,g,z⟩ := t.lift hp q m n
  have k := separated h.plain q l g x z t (by
    exact Set.disjoint_left.mpr (fun _ i j => j.2 i))
  exact (bit_zero _ _).mp ((independent h.plain q r l g).trans ((bit_zero _ _).mpr k))

theorem get_routes (hp : G.Planar) (q : Bank G U p) (m : Wide h p u)
    (k : Fintype.card I = 5) (n : ∀ i, ∃ w, Narrow h p w i)
    {F : I → I → D → Bit} (z : ∀ i j, TracePair G p (F i j) i j) :
    Routes (attainable h U p u) (fun a b i => F a b (p i)) := by
  constructor
  · rintro i j ⟨v,W,s⟩
    exact ⟨_,_,s.flip⟩
  intro i j l b d
  rcases three_ways q m k n d with a|a|a
  · exact Or.inl (a.valid hp q m n (z i j))
  · exact Or.inr (Or.inl (a.valid hp q m n (z i l)))
  exact Or.inr (Or.inr (a.valid hp q m n (z i b)))

theorem routes_other (hp : G.Planar) (q : Bank G U p) (m : Wide h p u)
    (k : Fintype.card I = 5) (n : ∀ i, ∃ w, Narrow h p w i)
    {F : I → I → D → Bit} (z : ∀ i j, TracePair G p (F i j) i j) :
    Routes (attainable h Uᶜ (G.edge ∘ p) u) (fun a b i => F a b (p i)) := by
  have n' (i) : ∃ w, Narrow h (G.edge ∘ p) w i := by
    obtain ⟨w,j⟩ := n i
    exact ⟨w,j.rev⟩
  have y := get_routes hp (q.reverse h.plain) m.rev k n' (F:=F)
    (fun i j => (z i j).rev h.plain)
  refine ⟨fun v => y.symm v,?_⟩
  intro a b c d t
  have e := y.split a b c d t
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := t
  simp only [SplitFour,Leg,comp_apply,(z a b).equal ac.symm bc.symm,
    (z a b).equal ad.symm bd.symm,(z a c).equal ab.symm bc,(z a c).equal ad.symm cd.symm,
    (z a d).equal ab.symm bd,(z a d).equal ac.symm cd] at e
  exact e

end Marginal

end Xinghan.Plane
