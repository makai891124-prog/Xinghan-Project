import JoinInverse
import JoinFreedom

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

variable [Fintype D]


abbrev Solutions (G : Hypermap D) := {a : D → Color // Tait G a}

abbrev Witnesses (G : Hypermap D) :=
  {q : (D → Bool) × (D → Bool) // Cover G q.1 q.2}

def record (h : G.Plain) (a : Solutions G) : Witnesses G × (Parts G.glink → Bool) :=
  (⟨(selected a.val,sameBit G a.val),write_cover h a.property⟩,samples G (phase G a.val))

theorem record_inj (h : G.Plain) : Injective (record h) := by
  intro a b e
  have i : selected a.val = selected b.val :=
    congrArg (fun w => w.1.val.1) e
  have j : sameBit G a.val = sameBit G b.val :=
    congrArg (fun w => w.1.val.2) e
  have t := extract a.property
  rw [i,j] at t
  have k := t.unique h (selected_perfect b.property).both (extract b.property)
    (congrArg Prod.snd e)
  apply Subtype.ext
  exact (recover_edges a.property).symm.trans
    ((congrArg₂ edgeColors i k).trans (recover_edges b.property))

theorem record_surj (h : G.PlainCubic) (hp : G.Planar) : Surjective (record h.plain) := by
  rintro ⟨⟨⟨M,H⟩,c⟩,r⟩
  change Cover G M H at c
  obtain ⟨z,t,y⟩ := c.prescribe h hp r
  refine ⟨⟨_,c.tait t⟩,Prod.ext (Subtype.ext ?_) ?_⟩
  · exact Prod.ext (selected_colors M z) (bits_colors c t)
  change samples G (phase G (edgeColors M z)) = r
  rw [phase_colors c.matchG t,y]

def exactRecord (h : G.PlainCubic) (hp : G.Planar) :
    Solutions G ≃ Witnesses G × (Parts G.glink → Bool) :=
  Equiv.ofBijective _ ⟨record_inj h.plain,record_surj h hp⟩

theorem count_exact [DecidableEq D] (h : G.PlainCubic) (hp : G.Planar) :
    Fintype.card (Solutions G) =
      Fintype.card (Witnesses G) * 2 ^ nComp G.glink Set.univ := by
  rw [Fintype.card_congr (exactRecord h hp),Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,count_parts]

end Pairing

end Xinghan.Plane
